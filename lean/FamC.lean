import FamB
namespace Fam

/-- the residue m*a mod n -/
def M (m n a : Nat) : Nat := (m*a) % n

/-- centre values; index e stands for arcs with k = n-1-e elements -/
def X (n m : Nat) : Nat → Nat × Nat
  | 0 => (1, 1)
  | e+1 => (1 + Fv n (M m n (n-1-e)) (X n m e) (2*m+1), 1 + Fv n (M m n (n-1-e)) (X n m e) (2*m+2))

/-- the potential of an arc with k elements and the walker at place u -/
def F (n m k u : Nat) : Nat := Fv n (M m n k) (X n m (n-1-k)) u

theorem M_lt {m n a : Nat} (hn : 4 ≤ n) : M m n a < n := Nat.mod_lt _ (by omega)

theorem X_close {n m : Nat} (hn : 4 ≤ n) (hmn : 2*m+1 ≤ n) (e : Nat) :
    (X n m e).1 ≤ (X n m e).2 + 1 ∧ (X n m e).2 ≤ (X n m e).1 + 1 := by
  cases e with
  | zero => exact ⟨Nat.le_succ 1, Nat.le_succ 1⟩
  | succ e =>
    have a := Fv_up (u := 2*m+1) (X n m e) (by omega) (M_lt (m := m) (a := n-1-e) hn) hn
    have b := Fv_dn (u := 2*m+2) (X n m e) (by omega) (M_lt (m := m) (a := n-1-e) hn) hn
    have c : up n (2*m+1) = 2*m+2 := by unfold up; split <;> omega
    have d : dn n (2*m+2) = 2*m+1 := by unfold dn; split <;> omega
    rw [c] at a; rw [d] at b
    simp only [X]; omega

theorem X_succ {n m k : Nat} (hkn : k + 1 < n) :
    X n m (n-1-k) = (1 + F n m (k+1) (2*m+1), 1 + F n m (k+1) (2*m+2)) := by
  obtain ⟨e, he⟩ : ∃ e, n - 1 - k = e + 1 := ⟨n-2-k, by omega⟩
  have h1 : n - 1 - e = k + 1 := by omega
  have h2 : n - 1 - (k+1) = e := by omega
  rw [he]; simp only [X, F, h1, h2]

theorem M_succ {m n k : Nat} (hn : 4 ≤ n) (hm : m < n) :
    M m n (k+1) = M m n k + m ∨ M m n (k+1) + n = M m n k + m := by
  have h : M m n (k+1) = (M m n k + m) % n := by
    unfold M; rw [Nat.mul_succ, Nat.mod_add_mod]
  have hk := M_lt (m := m) (a := k) hn
  rw [h]
  rcases Nat.lt_or_ge (M m n k + m) n with q | q
  · left; exact Nat.mod_eq_of_lt q
  · right; rw [Nat.mod_eq_sub_mod q, Nat.mod_eq_of_lt (by omega)]; omega

/-- values at the ends, for arcs that are not one short of everything -/
theorem F_ext {n m k : Nat} (hn : 4 ≤ n) (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n) (hkn : k + 1 < n)
    (hj : 1 ≤ M m n k) :
    F n m k 0 = F n m (k+1) (2*m+1) + 1 ∧ F n m k 1 = F n m (k+1) (2*m+2) + 1 ∧
    F n m k (2*M m n k+1) = F n m (k+1) (2*M m n k) + 1 ∧
    F n m k (2*M m n k) = F n m (k+1) (2*M m n k-1) + 1 := by
  have hjn := M_lt (m := m) (a := k) hn
  obtain ⟨c1, c2⟩ := X_close hn hmn (n-1-k)
  obtain ⟨a, b, c, d⟩ := Fv_ends (X n m (n-1-k)) hjn hj hn c1 c2
  obtain ⟨s1, s2⟩ := Fv_sym (X n m (n-1-(k+1))) hn hj hjn hm hmn (M_succ (k := k) hn (by omega))
  have x := X_succ (m := m) hkn
  have x1 : (X n m (n-1-k)).1 = 1 + F n m (k+1) (2*m+1) := by rw [x]
  have x2 : (X n m (n-1-k)).2 = 1 + F n m (k+1) (2*m+2) := by rw [x]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Fv _ _ _ _ = _; rw [a, x1]; omega
  · show Fv _ _ _ _ = _; rw [b, x2]; omega
  · show Fv _ _ _ _ = Fv _ _ _ _ + 1; rw [c, x1, s1]; unfold F; omega
  · show Fv _ _ _ _ = Fv _ _ _ _ + 1; rw [d, x2, s2]; unfold F; omega

/-- one short of everything: every end is at distance 1 -/
theorem F_last {n m : Nat} (hn : 4 ≤ n) (hj : 1 ≤ M m n (n-1)) :
    F n m (n-1) 0 = 1 ∧ F n m (n-1) 1 = 1 ∧
    F n m (n-1) (2*M m n (n-1)+1) = 1 ∧ F n m (n-1) (2*M m n (n-1)) = 1 := by
  have h : X n m (n-1-(n-1)) = (1, 1) := by rw [Nat.sub_self]; rfl
  have := Fv_ends (n := n) (j := M m n (n-1)) (1, 1) (M_lt hn) hj hn (by decide) (by decide)
  unfold F; rw [h]; exact this

/-- making the arc smaller never helps -/
theorem F_shr {n m k u u' : Nat} (hn : 4 ≤ n) (hmn : 2*m+1 ≤ n) (hk : 2 ≤ k) (hkn : k < n)
    (hj : 1 ≤ M m n k) (hu : u = 0 ∨ u = 1 ∨ u = 2*M m n k ∨ u = 2*M m n k+1) :
    F n m k u ≤ F n m (k-1) u' + 1 := by
  obtain ⟨c1, c2⟩ := X_close hn hmn (n-1-k)
  obtain ⟨a, b, c, d⟩ := Fv_ends (X n m (n-1-k)) (M_lt (m := m) (a := k) hn) hj hn c1 c2
  have g1 := Fv_ge (n := n) (j := M m n (k-1)) (u := u') (X n m (n-1-(k-1)))
  have x := X_succ (n := n) (m := m) (k := k-1) (by omega)
  rw [show k - 1 + 1 = k by omega] at x
  have g2 := Fv_ge (n := n) (j := M m n k) (u := 2*m+1) (X n m (n-1-k))
  have g3 := Fv_ge (n := n) (j := M m n k) (u := 2*m+2) (X n m (n-1-k))
  show Fv n (M m n k) (X n m (n-1-k)) u ≤ Fv n (M m n (k-1)) (X n m (n-1-(k-1))) u' + 1
  rw [x] at g1 ⊢
  simp only [F] at g1 ⊢
  rcases hu with h | h | h | h <;> subst h
  · rw [a]; omega
  · rw [b]; omega
  · rw [d]; omega
  · rw [c]; omega

end Fam
