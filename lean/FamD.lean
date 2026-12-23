import FamC
namespace Fam

variable {m n g : Nat}

theorem M_zero : M m n 0 = 0 := by simp [M]
theorem M_one (h : m < n) : M m n 1 = m := by simp [M, Nat.mod_eq_of_lt h]
theorem M_per (a : Nat) : M m n (a+n) = M m n a := by
  unfold M; rw [Nat.mul_add, Nat.add_mul_mod_self_right]
theorem M_n : M m n n = 0 := by have := M_per (m := m) (n := n) 0; rwa [Nat.zero_add, M_zero] at this

/-- shifting by g lowers the residue by one -/
theorem M_shift (hn : 4 ≤ n) (hg : (g*m+1) % n = 0) (a : Nat) :
    M m n (a+g) + 1 = M m n a ∨ (M m n (a+g) + 1 = n ∧ M m n a = 0) := by
  have h : (M m n (a+g) + 1) % n = M m n a := by
    unfold M
    rw [Nat.mod_add_mod, Nat.mul_add, Nat.add_assoc, Nat.mul_comm m g, Nat.add_mod, hg, Nat.add_zero,
      Nat.mod_mod]
  have hl := M_lt (m := m) (a := a+g) hn
  rcases Nat.lt_or_ge (M m n (a+g) + 1) n with q | q
  · left; rw [← h, Nat.mod_eq_of_lt q]
  · right
    have q : M m n (a+g) + 1 = n := by omega
    exact ⟨q, by rw [← h, q, Nat.mod_self]⟩

/-- a ↦ m*a mod n is injective, with inverse given by -g -/
theorem M_inv (hn : 4 ≤ n) (hg : (g*m+1) % n = 0) (a : Nat) : (g * M m n a + a) % n = 0 := by
  have h1 : (g * M m n a) % n = (g * (m*a)) % n := by unfold M; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : g * (m*a) + a = (g*m+1) * a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
  rw [Nat.add_mod, h1, ← Nat.add_mod, h2, Nat.mul_mod, hg, Nat.zero_mul, Nat.zero_mod]

theorem M_inj (hn : 4 ≤ n) (hg : (g*m+1) % n = 0) {a b : Nat} (ha : a < n) (hb : b < n)
    (h : M m n a = M m n b) : a = b := by
  have x := M_inv hn hg a
  have y := M_inv hn hg b
  rw [h] at x
  generalize g * M m n b = t at x y
  have hx : (t % n + a) % n = 0 := by rw [Nat.mod_add_mod]; exact x
  have hy : (t % n + b) % n = 0 := by rw [Nat.mod_add_mod]; exact y
  have ht : t % n < n := Nat.mod_lt _ (by omega)
  generalize t % n = s at hx hy ht
  have key : ∀ c, c < n → (s + c) % n = 0 → s + c = 0 ∨ s + c = n := by
    intro c hc hh
    rcases Nat.lt_or_ge (s+c) n with q | q
    · left; rwa [Nat.mod_eq_of_lt q] at hh
    · right; rw [Nat.mod_eq_sub_mod q, Nat.mod_eq_of_lt (by omega)] at hh; omega
  have := key a ha hx
  have := key b hb hy
  omega

theorem M_pos (hn : 4 ≤ n) (hg : (g*m+1) % n = 0) {a : Nat} (ha : a < n) (h : a ≠ 0) :
    1 ≤ M m n a := by
  rcases Nat.eq_zero_or_pos (M m n a) with q | q
  · exact absurd (M_inj hn hg ha (by omega) (q.trans M_zero.symm)) h
  · exact q

end Fam
