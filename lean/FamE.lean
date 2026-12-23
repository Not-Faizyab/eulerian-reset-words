import FamA2
import FamA3
import FamD
namespace Fam

variable {m n g : Nat}

/-- the walker's place relative to the right end of the arc -/
def pos (n m a : Nat) (e : Bool) : Nat :=
  match e with
  | true  => 2 * M m n a
  | false => 2 * M m n (a+1) + 1

theorem pos_lt (hn : 4 ≤ n) (a : Nat) (e : Bool) : pos n m a e < 2*n := by
  cases e <;> simp only [pos]
  · have := M_lt (m := m) (a := a+1) hn; omega
  · have := M_lt (m := m) (a := a) hn; omega

theorem M_wrap {x : Nat} (_ : x < 2*n) : M m n (wrap n x) = M m n x := by
  unfold wrap; split
  · rfl
  · rw [← M_per (x-n), show x - n + n = x by omega]
theorem M_wrap1 {x : Nat} (_ : x < 2*n) : M m n (wrap n x + 1) = M m n (x+1) := by
  unfold wrap; split
  · rfl
  · rw [← M_per (x-n+1), show x - n + 1 + n = x + 1 by omega]

/-- one letter, seen by the potential -/
theorem lower_step (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n)
    (hg : (g*m+1) % n = 0) {a k : Nat} {e : Bool} (l : Bool) (ha : a < n) (hk : 1 ≤ k) (hkn : k < n) :
    ((nxt n g l a e k).2.2 = n ∧ F n m k (pos n m a e) = 1) ∨ (nxt n g l a e k).2.2 = 0 ∨
    (1 ≤ (nxt n g l a e k).2.2 ∧ (nxt n g l a e k).2.2 < n ∧
      F n m k (pos n m a e) ≤ F n m (nxt n g l a e k).2.2
        (pos n m (nxt n g l a e k).1 (nxt n g l a e k).2.1) + 1 ∧
      ((nxt n g l a e k).2.2 = k + 1 → F n m k (pos n m a e) = F n m (nxt n g l a e k).2.2
        (pos n m (nxt n g l a e k).1 (nxt n g l a e k).2.1) + 1)) := by
  have hjp : 1 ≤ M m n k := M_pos hn hg hkn (by omega)
  have hjl := M_lt (m := m) (a := k) hn
  have hF : ∀ u, u < 2*n → F n m k u ≤ F n m k (up n u) + 1 ∧ F n m k u ≤ F n m k (dn n u) + 1 :=
    fun u hu => ⟨Fv_up _ hu hjl hn, Fv_dn _ hu hjl hn⟩
  have full : k + 1 = n → F n m k 0 = 1 ∧ F n m k 1 = 1 ∧ F n m k (2*M m n k+1) = 1 ∧
      F n m k (2*M m n k) = 1 := by
    intro h
    obtain rfl : k = n - 1 := by omega
    exact F_last hn hjp
  have ex := fun h : k + 1 < n => F_ext hn hm hmn h hjp
  have shr : ∀ u u', (u = 0 ∨ u = 1 ∨ u = 2*M m n k ∨ u = 2*M m n k+1) → 2 ≤ k →
      F n m k u ≤ F n m (k-1) u' + 1 := fun u u' h h2 => F_shr hn hmn h2 hkn hjp h
  cases l <;> cases e <;> simp only [nxt]
  · -- c from the right place
    by_cases h1 : a + 1 = k
    · rw [if_pos h1]; simp only [pos]; rw [h1]
      by_cases h2 : k + 1 = n
      · exact Or.inl ⟨h2, (full h2).2.2.1⟩
      · have := (ex (by omega)).2.2.1
        exact Or.inr (Or.inr ⟨by omega, by omega, Nat.le_of_eq this, fun _ => this⟩)
    · rw [if_neg h1]
      by_cases h2 : a + 1 = n
      · rw [if_pos h2]; simp only [pos]; rw [h2, M_n]
        by_cases h3 : k = 1
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨by omega, by omega,
            shr _ _ (Or.inr (Or.inl rfl)) (by omega), fun h => by omega⟩)
      · rw [if_neg h2]; simp only [pos]
        have hl := M_lt (m := m) (a := a+1) hn
        have := (hF (2*M m n (a+1)+1) (by omega)).2
        rw [show dn n (2*M m n (a+1)+1) = 2*M m n (a+1) by unfold dn; split <;> omega] at this
        exact Or.inr (Or.inr ⟨hk, hkn, this, fun h => by omega⟩)
  · -- c from the left place
    by_cases h1 : a = 0
    · subst h1
      rw [if_pos rfl]; simp only [pos]; rw [M_zero, Nat.zero_add, M_one (by omega)]
      by_cases h2 : k + 1 = n
      · exact Or.inl ⟨h2, (full h2).1⟩
      · have := (ex (by omega)).1
        exact Or.inr (Or.inr ⟨by omega, by omega, Nat.le_of_eq this, fun _ => this⟩)
    · rw [if_neg h1]
      by_cases h2 : a = k
      · rw [if_pos h2]; simp only [pos]; rw [h2]
        by_cases h3 : k = 1
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨by omega, by omega,
            shr _ _ (Or.inr (Or.inr (Or.inl rfl))) (by omega), fun h => by omega⟩)
      · rw [if_neg h2]; simp only [pos]
        rw [show a - 1 + 1 = a by omega]
        have hl := M_lt (m := m) (a := a) hn
        have := (hF (2*M m n a) (by omega)).1
        rw [show up n (2*M m n a) = 2*M m n a+1 by unfold up; split <;> omega] at this
        exact Or.inr (Or.inr ⟨hk, hkn, this, fun h => by omega⟩)
  · -- d from the right place
    by_cases h1 : a + 1 = n
    · rw [if_pos h1]; simp only [pos]; rw [h1, M_n, M_wrap (by omega)]
      have s := M_shift hn hg (n+1-g)
      rw [show n + 1 - g + g = 1 + n by omega, M_per, M_one (by omega)] at s
      rw [show M m n (n+1-g) = m + 1 by omega]
      by_cases h2 : k + 1 = n
      · exact Or.inl ⟨h2, (full h2).2.1⟩
      · have := (ex (by omega)).2.1
        rw [show 2*(m+1) = 2*m+2 by omega]
        exact Or.inr (Or.inr ⟨by omega, by omega, Nat.le_of_eq this,
          fun _ => this⟩)
    · rw [if_neg h1]
      by_cases h2 : a + 1 = k
      · rw [if_pos h2]; simp only [pos]; rw [h2]
        by_cases h3 : k = 1
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨by omega, by omega,
            shr _ _ (Or.inr (Or.inr (Or.inr rfl))) (by omega), fun h => by omega⟩)
      · rw [if_neg h2]; simp only [pos]; rw [M_wrap (by omega)]
        have s := M_shift hn hg (n+a+1-g)
        rw [show n + a + 1 - g + g = a + 1 + n by omega, M_per] at s
        have hl := M_lt (m := m) (a := a+1) hn
        have hz := M_lt (m := m) (a := n+a+1-g) hn
        have := (hF (2*M m n (a+1)+1) (by omega)).1
        rw [show up n (2*M m n (a+1)+1) = 2*M m n (n+a+1-g) by unfold up; split <;> omega] at this
        exact Or.inr (Or.inr ⟨hk, hkn, this, fun h => by omega⟩)
  · -- d from the left place
    have s := M_shift hn hg a
    by_cases h1 : a = k
    · rw [if_pos h1]; simp only [pos]
      rw [M_wrap1 (by omega), show a + g - 1 + 1 = a + g by omega]
      rw [h1] at s ⊢
      rw [show 2*M m n (k+g)+1 = 2*M m n k-1 by omega]
      by_cases h2 : k + 1 = n
      · exact Or.inl ⟨h2, (full h2).2.2.2⟩
      · have := (ex (by omega)).2.2.2
        exact Or.inr (Or.inr ⟨by omega, by omega, Nat.le_of_eq this, fun _ => this⟩)
    · rw [if_neg h1]
      by_cases h2 : a = 0
      · rw [if_pos h2]; simp only [pos]; rw [h2, M_zero]
        by_cases h3 : k = 1
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr ⟨by omega, by omega,
            shr _ _ (Or.inl rfl) (by omega), fun h => by omega⟩)
      · rw [if_neg h2]; simp only [pos]
        rw [M_wrap1 (by omega), show a + g - 1 + 1 = a + g by omega]
        have hp := M_pos hn hg ha h2
        have hl := M_lt (m := m) (a := a) hn
        have := (hF (2*M m n a) (by omega)).2
        rw [show dn n (2*M m n a) = 2*M m n (a+g)+1 by unfold dn; split <;> omega] at this
        exact Or.inr (Or.inr ⟨hk, hkn, this, fun h => by omega⟩)

end Fam
