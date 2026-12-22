/-
Two-letter Eulerian automata with n = 2m+1 states (m ≥ 2) whose shortest reset word has
length exactly (n^2-5)/2.  Core Lean only, no Mathlib.

States 0..n-1.
  letter c (false): 0 ↦ 0, 1 ↦ 0, y ↦ n+1-y  (2 ≤ y)
  letter d (true) : n-1 ↦ 1, y ↦ n-1-y       (y ≤ n-2)
-/
namespace ResetOdd

def stepC (n y : Nat) : Nat := if y ≤ 1 then 0 else n + 1 - y
def stepD (n y : Nat) : Nat := if y + 1 = n then 1 else n - 1 - y
def step (n : Nat) : Bool → Nat → Nat
  | false => stepC n
  | true  => stepD n
/-- apply a word, first letter first -/
def run (n : Nat) : List Bool → Nat → Nat
  | [], y => y
  | l :: w, y => run n w (step n l y)
/-- `w` is a reset word: it sends all states to one state -/
def Resets (n : Nat) (w : List Bool) : Prop := ∃ q, ∀ y, y < n → run n w y = q

/-! ### The automaton is Eulerian -/

theorem step_lt {n : Nat} (hn : 5 ≤ n) (l : Bool) {y : Nat} (hy : y < n) : step n l y < n := by
  cases l <;> simp only [step, stepC, stepD] <;> split <;> omega

/-- every state has exactly two incoming arrows -/
theorem indegree_two {n : Nat} (hn : 5 ≤ n) {x : Nat} (hx : x < n) :
    ∃ p₁ p₂ : Bool × Nat, p₁ ≠ p₂ ∧
      ∀ p : Bool × Nat, (p.2 < n ∧ step n p.1 p.2 = x) ↔ (p = p₁ ∨ p = p₂) := by
  have key : ∀ (l : Bool) (y : Nat), (y < n ∧ step n l y = x) ↔
      ((l = false ∧ y < n ∧ ((y ≤ 1 ∧ x = 0) ∨ (2 ≤ y ∧ x + y = n + 1))) ∨
       (l = true ∧ y < n ∧ ((y + 1 = n ∧ x = 1) ∨ (y + 1 < n ∧ x + y + 1 = n)))) := by
    intro l y
    cases l <;> simp only [step, stepC, stepD] <;> split <;> simp <;> omega
  have fin : ∀ p₁ p₂ : Bool × Nat, p₁ ≠ p₂ →
      (∀ (l : Bool) (y : Nat), (y < n ∧ step n l y = x) ↔ ((l, y) = p₁ ∨ (l, y) = p₂)) →
      ∃ p₁ p₂ : Bool × Nat, p₁ ≠ p₂ ∧
        ∀ p : Bool × Nat, (p.2 < n ∧ step n p.1 p.2 = x) ↔ (p = p₁ ∨ p = p₂) :=
    fun p₁ p₂ h h' => ⟨p₁, p₂, h, fun p => h' p.1 p.2⟩
  by_cases h0 : x = 0
  · refine fin (false, 0) (false, 1) (by simp) fun l y => ?_
    rw [key]; cases l <;> simp <;> omega
  · by_cases h1 : x = 1
    · refine fin (true, n-1) (true, n-2) (by simp; omega) fun l y => ?_
      rw [key]; cases l <;> simp <;> omega
    · refine fin (false, n+1-x) (true, n-1-x) (by simp) fun l y => ?_
      rw [key]; cases l <;> simp <;> omega

theorem run_append (n : Nat) (u v : List Bool) (y : Nat) :
    run n (u ++ v) y = run n v (run n u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons l u ih => simp [run, ih]

def Reach (n x y : Nat) : Prop := ∃ w, run n w x = y

theorem Reach.trans {n x y z : Nat} : Reach n x y → Reach n y z → Reach n x z := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩; exact ⟨u ++ v, by rw [run_append, hu, hv]⟩

theorem reach_two {n y : Nat} (h : y + 3 ≤ n) : Reach n y (y+2) := by
  refine ⟨[true, false], ?_⟩
  have h1 : stepD n y = n - 1 - y := if_neg (by omega)
  have h2 : stepC n (n - 1 - y) = n + 1 - (n - 1 - y) := if_neg (by omega)
  show stepC n (stepD n y) = y + 2
  rw [h1, h2]; omega

theorem reach_add {n y : Nat} (i : Nat) (h : y + 2*i + 1 ≤ n) : Reach n y (y+2*i) := by
  induction i with
  | zero => exact ⟨[], rfl⟩
  | succ i ih => exact (ih (by omega)).trans (reach_two (n := n) (y := y + 2*i) (by omega))

theorem last_one {n : Nat} (hn : 5 ≤ n) : Reach n (n-1) 1 :=
  ⟨[true], by simp only [run, step, stepD]; rw [if_pos (by omega)]⟩

theorem to_zero {m x : Nat} (hm : 2 ≤ m) (hx : x < 2*m+1) : Reach (2*m+1) x 0 := by
  have h1 : Reach (2*m+1) 1 0 := ⟨[false], by simp [run, step, stepC]⟩
  have hl := last_one (n := 2*m+1) (by omega)
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have := reach_add (n := 2*m+1) (y := x) (m - x/2) (by omega)
    rw [show x + 2*(m - x/2) = 2*m+1-1 by omega] at this
    exact (this.trans hl).trans h1
  · have := reach_add (n := 2*m+1) (y := x) (m - 1 - x/2) (by omega)
    rw [show x + 2*(m - 1 - x/2) = 2*m-1 by omega] at this
    have h2 : Reach (2*m+1) (2*m-1) 1 :=
      ⟨[true], by simp only [run, step, stepD]; rw [if_neg (by omega)]; omega⟩
    exact (this.trans h2).trans h1

theorem from_zero {m y : Nat} (hm : 2 ≤ m) (hy : y < 2*m+1) : Reach (2*m+1) 0 y := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · have := reach_add (n := 2*m+1) (y := 0) (y/2) (by omega)
    rwa [show 0 + 2*(y/2) = y by omega] at this
  · have a := reach_add (n := 2*m+1) (y := 0) m (by omega)
    rw [show 0 + 2*m = 2*m+1-1 by omega] at a
    have b := reach_add (n := 2*m+1) (y := 1) (y/2) (by omega)
    rw [show 1 + 2*(y/2) = y by omega] at b
    exact (a.trans (last_one (by omega))).trans b

theorem strongly_connected {m x y : Nat} (hm : 2 ≤ m) (hx : x < 2*m+1) (hy : y < 2*m+1) :
    Reach (2*m+1) x y := (to_zero hm hx).trans (from_zero hm hy)

/-! ### Arcs.  `Mem n a e k y`: y lies in the arc with parameters (a, e, k) -/

def Mem (n a : Nat) (e : Bool) (k y : Nat) : Prop :=
  match e with
  | true  => if y ≤ a then a - y < k else a + n - y < k
  | false => if a + y < n then a + y < k else a + y - n < k

/-- parameters of the preimage of an arc under a letter -/
def nxt (n : Nat) (l : Bool) (a : Nat) (e : Bool) (k : Nat) : Nat × Bool × Nat :=
  match l, e with
  | false, true  => if a = 0 then (0, false, k+1) else if a = k then (a-1, false, k-1) else (a-1, false, k)
  | false, false => if a + 1 = k then (a+1, true, k+1) else if a + 1 = n then (n-1, true, k-1) else (a+1, true, k)
  | true,  true  => if a = k then (if a + 1 = n then 0 else a+1, false, k+1) else if a = 0 then (0, false, k-1)
                    else if a + 1 = n then (0, false, k) else (a+1, false, k)
  | true,  false => if a + 1 = n then (n-1, true, k+1) else if a + 1 = k then (if a = 0 then n-1 else a-1, true, k-1)
                    else if a = 0 then (n-1, true, k) else (a-1, true, k)

theorem mem_nxt {n a k y : Nat} {e l : Bool} (hn : 5 ≤ n) (ha : a < n) (hk : 1 ≤ k) (hkn : k < n)
    (hy : y < n) :
    Mem n a e k (step n l y) ↔ Mem n (nxt n l a e k).1 (nxt n l a e k).2.1 (nxt n l a e k).2.2 y := by
  cases l <;> cases e <;> simp only [step, stepC, stepD, nxt] <;> (repeat' split) <;>
    simp only [Mem] <;> (repeat' split) <;> omega

theorem nxt_lt {n a k : Nat} {e l : Bool} (hn : 5 ≤ n) (ha : a < n) (hk : 1 ≤ k) (hkn : k < n) :
    (nxt n l a e k).1 < n ∧ (nxt n l a e k).2.2 ≤ n := by
  cases l <;> cases e <;> simp only [nxt] <;> (repeat' split) <;> constructor <;> simp only [] <;> omega

/-! ### The potential -/

/-- position of the walker relative to the right end of the arc, in 0..2n -/
def pos (n a : Nat) (e : Bool) : Nat :=
  match e with
  | true  => if a % 2 = 0 then 2*n - a else n - a
  | false => if a % 2 = 0 then n - a else 2*n - a

/-- circular distance modulo 2n of two numbers in 0..2n -/
def cd (n s t : Nat) : Nat := min (max s t - min s t) (2*n - (max s t - min s t))

def dst (n k t : Nat) : Nat :=
  if k + 1 = n then min (min (cd n t 0) (cd n t 1)) (min (cd n t (n+1)) (cd n t (n+2)))
  else if k % 2 = 1 then min (cd n t 1) (cd n t (n-k))
  else min (cd n t 0) (cd n t (2*n+1-k))

def V (m k : Nat) : Nat :=
  if k = 2*m then 1
  else if k % 2 = 1 then 2 + ((2*m-1-k)/2)*(2*m+4)
  else ((2*m-k)/2)*(2*m+2)

theorem V_last (m : Nat) : V m (2*m) = 1 := by simp [V]
theorem V_last' {m : Nat} (hm : 2 ≤ m) : V m (2*m-1) = 2 := by
  unfold V
  rw [if_neg (by omega), if_pos (by omega), show (2*m-1-(2*m-1))/2 = 0 by omega]; simp

theorem V_odd {m k : Nat} (h1 : k % 2 = 1) (h2 : k + 1 < 2*m) :
    V m k = V m (k+1) + (2*m+1-k) := by
  obtain ⟨i, hi⟩ : ∃ i, 2*m = k + 1 + 2*i := ⟨(2*m-k-1)/2, by omega⟩
  unfold V
  rw [if_neg (by omega), if_pos h1, if_neg (by omega), if_neg (by omega),
    show (2*m-1-k)/2 = i by omega, show (2*m-(k+1))/2 = i by omega,
    show 2*m+4 = (2*m+2)+2 by omega, Nat.mul_add i (2*m+2) 2]
  omega

theorem V_even {m k : Nat} (h1 : k % 2 = 0) (h2 : k < 2*m) :
    V m k = V m (k+1) + (k+2) := by
  obtain ⟨i, hi⟩ : ∃ i, 2*m = k + 2 + 2*i := ⟨(2*m-k-2)/2, by omega⟩
  unfold V
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show (2*m-1-(k+1))/2 = i by omega, show (2*m-k)/2 = i+1 by omega,
    show 2*m+4 = (2*m+2)+2 by omega, Nat.mul_add i (2*m+2) 2, Nat.add_mul i 1 (2*m+2)]
  omega

theorem V_one {m : Nat} (hm : 2 ≤ m) : 2 * V m 1 + 5 = (2*m+1)*(2*m+1) := by
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 2 := ⟨m-2, by omega⟩
  unfold V
  rw [if_neg (by omega), if_pos (by omega), show (2*(p+2)-1-1)/2 = p+1 by omega]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have : p * (2*p) = 2*p*p := by rw [Nat.mul_comm p (2*p)]
  have h2 : 2*p*(2*p) = 2*(2*p*p) := by rw [← Nat.mul_assoc, Nat.mul_comm (2*p) 2, Nat.mul_assoc 2 (2*p) p]
  omega

def Phi (m a : Nat) (e : Bool) (k : Nat) : Nat := V m k + dst (2*m+1) k (pos (2*m+1) a e)

/-- increments of V in the form used below -/
theorem V_facts {m k : Nat} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkn : k < 2*m) :
    (k + 1 = 2*m ∧ V m k = 2 ∧ V m (k+1) = 1) ∨
    (k + 1 < 2*m ∧ k % 2 = 1 ∧ V m k = V m (k+1) + (2*m+1-k)) ∨
    (k + 1 < 2*m ∧ k % 2 = 0 ∧ V m k = V m (k+1) + (k+2)) := by
  rcases Nat.lt_or_ge (k+1) (2*m) with h | h
  · rcases Nat.mod_two_eq_zero_or_one k with p | p
    · exact Or.inr (Or.inr ⟨h, p, V_even p hkn⟩)
    · exact Or.inr (Or.inl ⟨h, p, V_odd p h⟩)
  · have : k = 2*m-1 := by omega
    subst this
    refine Or.inl ⟨by omega, V_last' hm, ?_⟩
    rw [show 2*m-1+1 = 2*m by omega]; exact V_last m

end ResetOdd
