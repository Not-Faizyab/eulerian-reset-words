/-
The two-parameter family B(n,g): general facts.  Core Lean only, no Mathlib.
States 0..n-1 (residues mod n).
  letter c (false): 0 ↦ 0,        y ↦ 1-y      otherwise
  letter d (true) : 1-g ↦ 1,      y ↦ 1-g-y    otherwise
-/
namespace Fam

def stepC (n y : Nat) : Nat := if y = 0 then 0 else (n + 1 - y) % n
def stepD (n g y : Nat) : Nat := if y = (n + 1 - g) % n then 1 else (2*n + 1 - g - y) % n
def step (n g : Nat) : Bool → Nat → Nat
  | false => stepC n
  | true  => stepD n g
/-- apply a word, first letter first -/
def run (n g : Nat) : List Bool → Nat → Nat
  | [], y => y
  | l :: w, y => run n g w (step n g l y)
/-- `w` is a reset word: it sends all states to one state -/
def Resets (n g : Nat) (w : List Bool) : Prop := ∃ q, ∀ y, y < n → run n g w y = q
def Reach (n g x y : Nat) : Prop := ∃ w, run n g w x = y

theorem mod_cases {x n : Nat} (h : x < 2*n) :
    (x < n ∧ x % n = x) ∨ (n ≤ x ∧ x % n = x - n) := by
  rcases Nat.lt_or_ge x n with h1 | h1
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · refine Or.inr ⟨h1, ?_⟩
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- the letters without `%` -/
theorem stepC_eq {n y : Nat} (hn : 4 ≤ n) (hy : y < n) :
    stepC n y = if y ≤ 1 then 0 else n + 1 - y := by
  unfold stepC
  rcases mod_cases (x := n+1-y) (n := n) (by omega) with h | h <;> rw [h.2] <;>
    (repeat' split) <;> omega

theorem stepD_eq {n g y : Nat} (hn : 4 ≤ n) (hg : 1 ≤ g) (hgn : g < n) (hy : y < n) :
    stepD n g y = if g = 1 then (if y = 0 then 1 else n - y)
      else if y = n + 1 - g then 1 else if y < n + 1 - g then n + 1 - g - y else 2*n + 1 - g - y := by
  unfold stepD
  have a := mod_cases (x := n+1-g) (n := n) (by omega)
  by_cases h1 : g = 1
  · subst h1
    have a : (n + 1 - 1) % n = 0 := by rw [show n + 1 - 1 = n by omega]; exact Nat.mod_self n
    rw [a, if_pos rfl]
    by_cases h2 : y = 0
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2]
      rcases mod_cases (x := 2*n+1-1-y) (n := n) (by omega) with h | h <;> rw [h.2] <;> omega
  · rcases mod_cases (x := 2*n+1-g-y) (n := n) (by omega) with h | h <;> rw [h.2] <;>
      (repeat' split) <;> omega

theorem step_lt {n g : Nat} (hn : 4 ≤ n) (hg : 1 ≤ g) (hgn : g < n) (l : Bool) {y : Nat}
    (hy : y < n) : step n g l y < n := by
  cases l <;> simp only [step]
  · rw [stepC_eq hn hy]; split <;> omega
  · rw [stepD_eq hn hg hgn hy]; (repeat' split) <;> omega

theorem run_lt {n g : Nat} (hn : 4 ≤ n) (hg : 1 ≤ g) (hgn : g < n) :
    ∀ (w : List Bool) (y : Nat), y < n → run n g w y < n
  | [], _, hy => hy
  | l :: w, y, hy => run_lt hn hg hgn w _ (step_lt hn hg hgn l hy)

theorem run_append (n g : Nat) (u v : List Bool) (y : Nat) :
    run n g (u ++ v) y = run n g v (run n g u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons l u ih => simp [run, ih]

/-! ### Arcs -/

/-- y lies in the arc with parameters (a, e, k): `(a - y) mod n < k` or `(a + y) mod n < k` -/
def Mem (n a : Nat) (e : Bool) (k y : Nat) : Prop :=
  match e with
  | true  => if y ≤ a then a - y < k else a + n - y < k
  | false => if a + y < n then a + y < k else a + y - n < k

def wrap (n x : Nat) : Nat := if x < n then x else x - n

/-- parameters of the preimage of an arc under a letter -/
def nxt (n g : Nat) (l : Bool) (a : Nat) (e : Bool) (k : Nat) : Nat × Bool × Nat :=
  match l, e with
  | false, true  => if a = 0 then (0, false, k+1) else if a = k then (a-1, false, k-1) else (a-1, false, k)
  | false, false => if a + 1 = k then (a+1, true, k+1) else if a + 1 = n then (n-1, true, k-1) else (a+1, true, k)
  | true,  true  => if a = k then (wrap n (a+g-1), false, k+1)
                    else if a = 0 then (wrap n (n+g-2), false, k-1) else (wrap n (a+g-1), false, k)
  | true,  false => if a + 1 = n then (wrap n (n+1-g), true, k+1)
                    else if a + 1 = k then (wrap n (n+a+1-g), true, k-1) else (wrap n (n+a+1-g), true, k)

theorem nxt_lt {n g a k : Nat} {e l : Bool} (hn : 4 ≤ n) (hg : 1 ≤ g) (hgn : g < n) (ha : a < n)
    (hk : 1 ≤ k) (hkn : k < n) : (nxt n g l a e k).1 < n := by
  cases l <;> cases e <;> simp only [nxt, wrap] <;> (repeat' split) <;> simp only [] <;> omega

theorem mem_nxt_c {n g a k y : Nat} {e : Bool} (hn : 4 ≤ n) (ha : a < n) (hk : 1 ≤ k) (hkn : k < n)
    (hy : y < n) :
    Mem n a e k (step n g false y) ↔
      Mem n (nxt n g false a e k).1 (nxt n g false a e k).2.1 (nxt n g false a e k).2.2 y := by
  simp only [step]; rw [stepC_eq hn hy]
  cases e <;> simp only [nxt] <;> (repeat' split) <;> simp only [Mem] <;> (repeat' split) <;> omega

end Fam
