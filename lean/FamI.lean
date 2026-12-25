import FamF
import FamG
import FamH
import ResetF
/- The closed formula and the final statements. -/
namespace Fam
variable {m n g : Nat}

theorem S_shift (h : Nat → Nat) : ∀ N, S h (N+1) = h 0 + S (fun i => h (i+1)) N
  | 0 => by simp [S]
  | N+1 => by
    show S h (N+1) + h (N+1) = h 0 + (S (fun i => h (i+1)) N + h (N+1))
    rw [S_shift h N]; omega
theorem S_rev (f : Nat → Nat) : ∀ N, S (fun i => f (N-i)) N = S (fun i => f (i+1)) N
  | 0 => rfl
  | N+1 => by
    rw [S_shift]
    have : S (fun i => f (N+1-(i+1))) N = S (fun i => f (N-i)) N :=
      S_congr fun i _ => by rw [show N + 1 - (i+1) = N - i by omega]
    rw [this, S_rev f N]
    show f (N+1-0) + _ = S (fun i => f (i+1)) N + f (N+1)
    rw [Nat.sub_zero]; omega

/-- the starting potential is the sum of the costs over all residues -/
theorem V1_sum (hn : 4 ≤ n) (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n) (hg : (g*m+1) % n = 0) :
    V1 n m = S (cost n m) n := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n-3, by omega⟩
  have h := (stages hn hm hmn hg N (by omega)).2
  have h1 : V1 (N+3) m = S (fun i => cost (N+3) m (M m (N+3) (N+1-i))) (N+1) := h
  rw [h1, S_rev (fun k => cost (N+3) m (M m (N+3) k)) (N+1), ← S_scramble hn hg]
  -- add the terms k = 0 and k = n-1, which are zero
  have last : M m (N+3) (N+2) = N+3 - m := by
    have := M_succ (m := m) (n := N+3) (k := N+2) hn (by omega)
    rw [show N + 2 + 1 = N + 3 by omega, M_n] at this
    have := M_lt (m := m) (a := N+2) hn; omega
  show _ = S (fun k => cost (N+3) m (M m (N+3) k)) (N+2) + cost (N+3) m (M m (N+3) (N+2))
  rw [S_shift (fun k => cost (N+3) m (M m (N+3) k)) (N+1), last, M_zero]
  have z1 : cost (N+3) m 0 = 0 := by simp [cost]
  have z2 : cost (N+3) m (N+3-m) = 0 := by unfold cost; (repeat' split) <;> omega
  rw [z1, z2]; omega

theorem part1 (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n) : ∀ N, 1 ≤ N → N ≤ m → S (cost n m) (N+1) + 1 = N*(N+1)
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by
    have a : cost n m 0 = 0 := by simp [cost]
    have b : cost n m 1 = 1 := by simp [cost]
    simp only [S, a, b]
  | N+2, _, h => by
    have ih := part1 hm hmn (N+1) (by omega) (by omega)
    have c : cost n m (N+2) = 2*(N+2) := by unfold cost; (repeat' split) <;> omega
    show S (cost n m) (N+2) + cost n m (N+2) + 1 = _
    rw [c]
    have e : (N+2)*(N+2+1) = (N+1)*(N+1+1) + 2*(N+2) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    rw [show N + 1 + 1 = N + 2 by omega] at ih e
    omega

theorem part2 (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n) : ∀ t, t ≤ n - 2*m - 1 →
    S (cost n m) (m+1+t) + 1 = m*(m+1) + t*(2*m+2)
  | 0, _ => by rw [Nat.zero_mul]; exact part1 hm hmn m hm (Nat.le_refl m)
  | t+1, h => by
    have ih := part2 hm hmn t (by omega)
    have c : cost n m (m+1+t) = 2*m+2 := by unfold cost; (repeat' split) <;> omega
    show S (cost n m) (m+1+t) + cost n m (m+1+t) + 1 = _
    have e : (t+1)*(2*m+2) = t*(2*m+2) + (2*m+2) := Nat.succ_mul _ _
    rw [c, e]; omega

theorem part3 (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n) : ∀ s, s ≤ m - 1 →
    S (cost n m) (n-m+1+s) + 1 + s*s = m*(m+1) + (n-2*m-1)*(2*m+2) + s*(2*m+1)
  | 0, _ => by
    have h := part2 hm hmn (n-2*m-1) (Nat.le_refl _)
    rw [show m + 1 + (n-2*m-1) = n - m by omega] at h
    have c : cost n m (n-m) = 0 := by unfold cost; (repeat' split) <;> omega
    show S (cost n m) (n-m) + cost n m (n-m) + 1 + 0*0 = _
    rw [c]; omega
  | s+1, h => by
    have ih := part3 hm hmn s (by omega)
    have c : cost n m (n-m+1+s) = 2*(m-1-s)+2 := by unfold cost; (repeat' split) <;> omega
    show S (cost n m) (n-m+1+s) + cost n m (n-m+1+s) + 1 + (s+1)*(s+1) = _
    rw [c]
    have e1 : (s+1)*(s+1) = s*s + 2*s + 1 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]; omega
    have e2 : (s+1)*(2*m+1) = s*(2*m+1) + (2*m+1) := by rw [Nat.succ_mul]
    omega

/-- the value of the starting potential for n ≥ 2m+2 -/
theorem V1_value (hn : 4 ≤ n) (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n) (hg : (g*m+1) % n = 0) :
    V1 n m + 5 = 2*m*(n-2-m) + 2*n := by
  have h := part3 hm hmn (m-1) (Nat.le_refl _)
  rw [show n - m + 1 + (m-1) = n by omega, ← V1_sum hn hm hmn hg] at h
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m-1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = 2*(p+1)+2+r := ⟨n-2*(p+1)-2, by omega⟩
  rw [show p + 1 - 1 = p by omega, show 2*(p+1)+2+r-2*(p+1)-1 = r+1 by omega] at h
  rw [show 2*(p+1)+2+r-2-(p+1) = p+1+r by omega]
  generalize V1 (2*(p+1)+2+r) (p+1) = v at h ⊢
  grind

/-! ### The final statements -/

/-- `L` is the length of a shortest reset word, and the automaton is Eulerian -/
def Exact (n g L : Nat) : Prop :=
  (∀ x y, x < n → y < n → Reach n g x y) ∧
  (∀ x, x < n → ∃ p₁ p₂ : Bool × Nat, p₁ ≠ p₂ ∧
    ∀ p : Bool × Nat, (p.2 < n ∧ step n g p.1 p.2 = x) ↔ (p = p₁ ∨ p = p₂)) ∧
  (∃ w, Resets n g w ∧ w.length = L) ∧ (∀ w, Resets n g w → L ≤ w.length)

theorem exact_V1 (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n)
    (hg : (g*m+1) % n = 0) : Exact n g (V1 n m) := by
  obtain ⟨w, hw, hl⟩ := reset_attained hn hg1 hgn hm hmn hg
  exact ⟨fun _ _ hx hy => strongly_connected hn hg1 hgn hw hx hy,
    fun _ hx => indegree_two hn hg1 hgn hx, ⟨w, hw, hl⟩, reset_ge hn hg1 hgn hm hmn hg⟩

/-- Theorem 2 for n ≥ 2m+2.  (`g*m ≡ -1 mod n` forces gcd(m,n) = 1.) -/
theorem main_general (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n)
    (hg : (g*m+1) % n = 0) : Exact n g (2*m*(n-2-m) + 2*n - 5) := by
  have := exact_V1 hn hg1 hgn hm (by omega) hg
  rwa [show V1 n m = 2*m*(n-2-m) + 2*n - 5 by have := V1_value hn hm hmn hg; omega] at this

/-- for n = 2m+1 the letters are those of the odd-case file -/
theorem step_odd (hm : 2 ≤ m) (l : Bool) {y : Nat} (hy : y < 2*m+1) :
    step (2*m+1) 2 l y = ResetOdd.step (2*m+1) l y := by
  cases l
  · simp only [step, ResetOdd.step, ResetOdd.stepC]; exact stepC_eq (by omega) hy
  · simp only [step, ResetOdd.step, ResetOdd.stepD]
    rw [stepD_eq (by omega) (by omega) (by omega) hy]; (repeat' split) <;> omega

theorem run_odd (hm : 2 ≤ m) : ∀ (w : List Bool) (y : Nat), y < 2*m+1 →
    run (2*m+1) 2 w y = ResetOdd.run (2*m+1) w y
  | [], _, _ => rfl
  | l :: w, y, hy => by
    show run (2*m+1) 2 w (step (2*m+1) 2 l y) = ResetOdd.run (2*m+1) w (ResetOdd.step (2*m+1) l y)
    rw [← step_odd hm l hy]
    exact run_odd hm w _ (step_lt (by omega) (by omega) (by omega) l hy)

/-- Theorem 2 for n = 2m+1, where g = 2 -/
theorem main_odd (hm : 2 ≤ m) : Exact (2*m+1) 2 (((2*m+1)*(2*m+1) - 5) / 2) := by
  have base := exact_V1 (n := 2*m+1) (g := 2) (m := m) (by omega) (by omega) (by omega) (by omega)
    (Nat.le_refl _) (Nat.mod_self _)
  obtain ⟨_, _, ⟨w, hw, hl⟩, hmin⟩ := base
  have tr : ∀ w, Resets (2*m+1) 2 w ↔ ResetOdd.Resets (2*m+1) w := fun w =>
    ⟨fun ⟨q, h⟩ => ⟨q, fun y hy => by rw [← run_odd hm w y hy]; exact h y hy⟩,
     fun ⟨q, h⟩ => ⟨q, fun y hy => by rw [run_odd hm w y hy]; exact h y hy⟩⟩
  obtain ⟨u, hu, hul⟩ := ResetOdd.reset_length_attained hm
  have a := hmin u ((tr u).2 hu)
  have b := ResetOdd.reset_length_ge hm w ((tr w).1 hw)
  have e : V1 (2*m+1) m = ((2*m+1)*(2*m+1) - 5) / 2 := by omega
  rw [← e]
  exact exact_V1 (by omega) (by omega) (by omega) (by omega) (Nat.le_refl _) (Nat.mod_self _)

/-- Corollary 3 (and the odd case): for every n ≥ 4 a two-letter Eulerian automaton with n states whose shortest reset
word has length (n²-5)/2 for odd n, (n²-6)/2 for n ≡ 0 and (n²-10)/2 for n ≡ 2 (mod 4). -/
theorem corollary_odd (hn : 5 ≤ n) (h : n % 2 = 1) : ∃ g, Exact n g ((n*n - 5) / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
  exact ⟨2, main_odd (by omega)⟩

theorem corollary_zero (hn : 4 ≤ n) (h : n % 4 = 0) : ∃ g, Exact n g ((n*n - 6) / 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = 4*s+4 := ⟨n/4-1, by omega⟩
  refine ⟨2*s+3, ?_⟩
  have hg : ((2*s+3)*(2*s+1)+1) % (4*s+4) = 0 := by
    have : (2*s+3)*(2*s+1)+1 = (4*s+4)*(s+1) := by grind
    rw [this]; exact Nat.mul_mod_right _ _
  have := main_general (n := 4*s+4) (g := 2*s+3) (m := 2*s+1) (by omega) (by omega) (by omega)
    (by omega) (by omega) hg
  rwa [show 2*(2*s+1)*(4*s+4-2-(2*s+1)) + 2*(4*s+4) - 5 = ((4*s+4)*(4*s+4) - 6) / 2 by
    rw [show 4*s+4-2-(2*s+1) = 2*s+1 by omega]
    have : (4*s+4)*(4*s+4) = 2*(2*(2*s+1)*(2*s+1) + 2*(4*s+4) - 5) + 6 := by
      have : 2*(2*s+1)*(2*s+1) + 2*(4*s+4) = 8*(s*s) + 16*s + 10 := by grind
      have : (4*s+4)*(4*s+4) = 16*(s*s) + 32*s + 16 := by grind
      omega
    omega] at this

theorem corollary_two (hn : 6 ≤ n) (h : n % 4 = 2) : ∃ g, Exact n g ((n*n - 10) / 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, n = 4*s+6 := ⟨n/4-1, by omega⟩
  have val : 2*(2*s+1)*(4*s+6-2-(2*s+1)) + 2*(4*s+6) - 5 = ((4*s+6)*(4*s+6) - 10) / 2 := by
    rw [show 4*s+6-2-(2*s+1) = 2*s+3 by omega]
    have : 2*(2*s+1)*(2*s+3) + 2*(4*s+6) = 8*(s*s) + 24*s + 18 := by grind
    have : (4*s+6)*(4*s+6) = 16*(s*s) + 48*s + 36 := by grind
    omega
  rcases Nat.mod_two_eq_zero_or_one s with p | p
  · obtain ⟨t, rfl⟩ : ∃ t, s = 2*t := ⟨s/2, by omega⟩
    refine ⟨6*t+5, ?_⟩
    have hg : ((6*t+5)*(2*(2*t)+1)+1) % (4*(2*t)+6) = 0 := by
      have : (6*t+5)*(2*(2*t)+1)+1 = (4*(2*t)+6)*(3*t+1) := by grind
      rw [this]; exact Nat.mul_mod_right _ _
    have := main_general (n := 4*(2*t)+6) (g := 6*t+5) (m := 2*(2*t)+1) (by omega) (by omega) (by omega)
      (by omega) (by omega) hg
    rwa [val] at this
  · obtain ⟨t, rfl⟩ : ∃ t, s = 2*t+1 := ⟨s/2, by omega⟩
    refine ⟨2*t+3, ?_⟩
    have hg : ((2*t+3)*(2*(2*t+1)+1)+1) % (4*(2*t+1)+6) = 0 := by
      have : (2*t+3)*(2*(2*t+1)+1)+1 = (4*(2*t+1)+6)*(t+1) := by grind
      rw [this]; exact Nat.mul_mod_right _ _
    have := main_general (n := 4*(2*t+1)+6) (g := 2*t+3) (m := 2*(2*t+1)+1) (by omega) (by omega) (by omega)
      (by omega) (by omega) hg
    rwa [val] at this

end Fam

#print axioms Fam.main_general
#print axioms Fam.main_odd
#print axioms Fam.corollary_odd
#print axioms Fam.corollary_zero
#print axioms Fam.corollary_two
