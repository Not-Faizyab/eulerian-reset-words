import FamE
namespace Fam

variable {m n g : Nat}

/-- some letter lowers the potential by exactly 1 -/
theorem upper_step (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n)
    (hg : (g*m+1) % n = 0) {a k : Nat} {e : Bool} (ha : a < n) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ l, ((nxt n g l a e k).2.2 = n ∧ F n m k (pos n m a e) = 1) ∨
    (1 ≤ (nxt n g l a e k).2.2 ∧ (nxt n g l a e k).2.2 < n ∧
      F n m k (pos n m a e) = F n m (nxt n g l a e k).2.2
        (pos n m (nxt n g l a e k).1 (nxt n g l a e k).2.1) + 1) := by
  have step := fun l => lower_step (e := e) hn hg1 hgn hm hmn hg l ha hk hkn
  -- a letter that extends the arc
  have fromExt : ∀ l, (nxt n g l a e k).2.2 = k + 1 → ∃ l,
      ((nxt n g l a e k).2.2 = n ∧ F n m k (pos n m a e) = 1) ∨
      (1 ≤ (nxt n g l a e k).2.2 ∧ (nxt n g l a e k).2.2 < n ∧
        F n m k (pos n m a e) = F n m (nxt n g l a e k).2.2
          (pos n m (nxt n g l a e k).1 (nxt n g l a e k).2.1) + 1) := by
    intro l h
    rcases step l with s | s | ⟨s1, s2, _, s4⟩
    · exact ⟨l, Or.inl s⟩
    · omega
    · exact ⟨l, Or.inr ⟨s1, s2, s4 h⟩⟩
  cases e
  · by_cases h1 : a + 1 = k
    · exact fromExt false (by simp only [nxt]; rw [if_pos h1])
    by_cases h2 : a + 1 = n
    · exact fromExt true (by simp only [nxt]; rw [if_pos h2])
    have hl := M_lt (m := m) (a := a+1) hn
    have p1 : M m n (a+1) ≠ M m n k := fun h => h1 (M_inj hn hg (by omega) hkn h)
    have p0 := M_pos hn hg (a := a+1) (by omega) (by omega)
    have d := Fv_desc (n := n) (j := M m n k) (u := 2*M m n (a+1)+1) (X n m (n-1-k)) (by omega)
      (M_lt hn) hn (by omega) (by omega) (by omega) (by omega)
    have sc := step false
    have sd := step true
    simp only [nxt, if_neg h1, if_neg h2, pos] at sc sd
    rw [M_wrap (by omega)] at sd
    have s := M_shift hn hg (n+a+1-g)
    rw [show n + a + 1 - g + g = a + 1 + n by omega, M_per] at s
    have hz := M_lt (m := m) (a := n+a+1-g) hn
    have u1 : up n (2*M m n (a+1)+1) = 2*M m n (n+a+1-g) := by unfold up; split <;> omega
    have u2 : dn n (2*M m n (a+1)+1) = 2*M m n (a+1) := by unfold dn; split <;> omega
    rw [u1, u2] at d
    rcases d with d | d
    · refine ⟨true, Or.inr ?_⟩
      simp only [nxt, if_neg h1, if_neg h2, pos]; rw [M_wrap (by omega)]
      refine ⟨hk, hkn, ?_⟩
      have : F n m k (2*M m n (n+a+1-g)) + 1 ≤ F n m k (2*M m n (a+1)+1) := d
      omega
    · refine ⟨false, Or.inr ?_⟩
      simp only [nxt, if_neg h1, if_neg h2, pos]
      refine ⟨hk, hkn, ?_⟩
      have : F n m k (2*M m n (a+1)) + 1 ≤ F n m k (2*M m n (a+1)+1) := d
      omega
  · by_cases h1 : a = 0
    · exact fromExt false (by simp only [nxt]; rw [if_pos h1])
    by_cases h2 : a = k
    · exact fromExt true (by simp only [nxt]; rw [if_pos h2])
    have hl := M_lt (m := m) (a := a) hn
    have p1 : M m n a ≠ M m n k := fun h => h2 (M_inj hn hg ha hkn h)
    have p0 := M_pos hn hg ha h1
    have d := Fv_desc (n := n) (j := M m n k) (u := 2*M m n a) (X n m (n-1-k)) (by omega)
      (M_lt hn) hn (by omega) (by omega) (by omega) (by omega)
    have sc := step false
    have sd := step true
    simp only [nxt, if_neg h1, if_neg h2, pos] at sc sd
    rw [M_wrap1 (by omega), show a + g - 1 + 1 = a + g by omega] at sd
    rw [show a - 1 + 1 = a by omega] at sc
    have s := M_shift hn hg a
    have u1 : up n (2*M m n a) = 2*M m n a+1 := by unfold up; split <;> omega
    have u2 : dn n (2*M m n a) = 2*M m n (a+g)+1 := by unfold dn; split <;> omega
    rw [u1, u2] at d
    rcases d with d | d
    · refine ⟨false, Or.inr ?_⟩
      simp only [nxt, if_neg h1, if_neg h2, pos]; rw [show a - 1 + 1 = a by omega]
      refine ⟨hk, hkn, ?_⟩
      have : F n m k (2*M m n a+1) + 1 ≤ F n m k (2*M m n a) := d
      omega
    · refine ⟨true, Or.inr ?_⟩
      simp only [nxt, if_neg h1, if_neg h2, pos]
      rw [M_wrap1 (by omega), show a + g - 1 + 1 = a + g by omega]
      refine ⟨hk, hkn, ?_⟩
      have : F n m k (2*M m n (a+g)+1) + 1 ≤ F n m k (2*M m n a) := d
      omega

/-! ### From letters to words -/

theorem mem_nxt (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) {a k y : Nat} {e l : Bool} (ha : a < n)
    (hk : 1 ≤ k) (hkn : k < n) (hy : y < n) :
    Mem n a e k (step n g l y) ↔ Mem n (nxt n g l a e k).1 (nxt n g l a e k).2.1 (nxt n g l a e k).2.2 y := by
  cases l
  · exact mem_nxt_c hn ha hk hkn hy
  · cases e
    · exact mem_nxt_d2 hn hg1 hgn ha hk hkn hy
    · exact mem_nxt_d1 hn hg1 hgn ha hk hkn hy

theorem mem_full {a y : Nat} {e : Bool} (ha : a < n) (hy : y < n) : Mem n a e n y := by
  cases e <;> simp only [Mem] <;> split <;> omega
theorem mem_empty {a y : Nat} {e : Bool} : ¬ Mem n a e 0 y := by
  cases e <;> simp only [Mem] <;> split <;> omega
theorem mem_proper {a k : Nat} {e : Bool} (ha : a < n) (hk : k < n) : ∃ y, y < n ∧ ¬ Mem n a e k y := by
  cases e
  · refine ⟨if a = 0 then n - 1 else n - 1 - a, ?_, ?_⟩
    · split <;> omega
    · simp only [Mem]; split <;> split <;> omega
  · refine ⟨if a + 1 = n then 0 else a + 1, ?_, ?_⟩
    · split <;> omega
    · simp only [Mem]; split <;> split <;> omega

/-- the smallest starting potential -/
def V1 (n m : Nat) : Nat := min (X n m (n-2)).1 (X n m (n-2)).2

theorem lower_words (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n)
    (hg : (g*m+1) % n = 0) {q : Nat} (hq : q < n) (w : List Bool) :
    V1 n m ≤ w.length ∨ (∀ y, y < n → run n g w y ≠ q) ∨
    ∃ a e k, a < n ∧ 1 ≤ k ∧ k < n ∧ V1 n m ≤ F n m k (pos n m a e) + w.length ∧
      ∀ y, y < n → (run n g w y = q ↔ Mem n a e k y) := by
  induction w with
  | nil =>
    refine Or.inr (Or.inr ⟨q, true, 1, hq, by omega, by omega, ?_, fun y hy => ?_⟩)
    · have := Fv_ge (n := n) (j := M m n 1) (u := pos n m q true) (X n m (n-1-1))
      exact Nat.le_trans this (Nat.le_add_right _ _)
    · simp only [run, Mem]; split <;> omega
  | cons l w ih =>
    rcases ih with ih | ih | ⟨a, e, k, ha, hk, hkn, hP, hM⟩
    · left; simp only [List.length_cons]; omega
    · right; left; intro y hy; exact ih _ (step_lt hn hg1 hgn l hy)
    · have hs := lower_step (e := e) hn hg1 hgn hm hmn hg l ha hk hkn
      have hlt := nxt_lt (l := l) (e := e) hn hg1 hgn ha hk hkn
      have hM' : ∀ y, y < n → (run n g (l :: w) y = q ↔
          Mem n (nxt n g l a e k).1 (nxt n g l a e k).2.1 (nxt n g l a e k).2.2 y) :=
        fun y hy => (hM _ (step_lt hn hg1 hgn l hy)).trans (mem_nxt hn hg1 hgn ha hk hkn hy)
      rcases hs with ⟨_, h⟩ | h | ⟨h1, h2, h3, _⟩
      · left; simp only [List.length_cons]; omega
      · right; left; intro y hy hh
        have := (hM' y hy).1 hh
        rw [h] at this; exact mem_empty this
      · refine Or.inr (Or.inr ⟨_, _, _, hlt, h1, h2, ?_, hM'⟩)
        simp only [List.length_cons]; omega

theorem upper_words (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n)
    (hg : (g*m+1) % n = 0) : ∀ (N a : Nat) (e : Bool) (k : Nat), a < n → 1 ≤ k → k < n →
    F n m k (pos n m a e) = N → ∃ u : List Bool, u.length = N ∧
      ∀ y, y < n → Mem n a e k (run n g u y) := by
  intro N
  induction N with
  | zero =>
    intro a e k ha hk hkn h
    obtain ⟨l, h' | h'⟩ := upper_step (e := e) hn hg1 hgn hm hmn hg ha hk hkn <;> omega
  | succ N ih =>
    intro a e k ha hk hkn h
    obtain ⟨l, h' | h'⟩ := upper_step (e := e) hn hg1 hgn hm hmn hg ha hk hkn
    · have hlt := nxt_lt (l := l) (e := e) hn hg1 hgn ha hk hkn
      refine ⟨[l], by simp; omega, fun y hy => ?_⟩
      refine (mem_nxt hn hg1 hgn ha hk hkn hy).2 ?_
      rw [h'.1]; exact mem_full hlt hy
    · have hlt := nxt_lt (l := l) (e := e) hn hg1 hgn ha hk hkn
      have hN : F n m (nxt n g l a e k).2.2 (pos n m (nxt n g l a e k).1 (nxt n g l a e k).2.1) = N := by
        have := h'.2.2; omega
      obtain ⟨u, hu, hM⟩ := ih _ _ _ hlt h'.1 h'.2.1 hN
      refine ⟨u ++ [l], by simp [hu], fun y hy => ?_⟩
      rw [run_append]
      exact (mem_nxt hn hg1 hgn ha hk hkn (run_lt hn hg1 hgn u y hy)).2 (hM y hy)

/-- the reset threshold is `V1 n m` -/
theorem reset_ge (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n)
    (hg : (g*m+1) % n = 0) (w : List Bool) (h : Resets n g w) : V1 n m ≤ w.length := by
  obtain ⟨q, hq⟩ := h
  have hq' : q < n := by
    have := run_lt hn hg1 hgn w 0 (by omega); rwa [hq 0 (by omega)] at this
  rcases lower_words hn hg1 hgn hm hmn hg hq' w with h | h | ⟨a, e, k, ha, _, hkn, _, hM⟩
  · exact h
  · exact absurd (hq 0 (by omega)) (h 0 (by omega))
  · obtain ⟨y, hy, hx⟩ := mem_proper (e := e) ha hkn
    exact absurd ((hM y hy).1 (hq y hy)) hx

theorem reset_attained (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n)
    (hg : (g*m+1) % n = 0) : ∃ w, Resets n g w ∧ w.length = V1 n m := by
  have c := X_close hn hmn (n-2)
  have e := Fv_ends (n := n) (j := M m n 1) (X n m (n-2)) (M_lt hn)
    (M_pos hn hg (by omega) (by omega)) hn c.1 c.2
  -- start at the right end (place 0) or at the left end (place 2j)
  have start : ∃ a, a < n ∧ F n m 1 (pos n m a true) = V1 n m := by
    unfold F V1 pos
    rw [show n - 1 - 1 = n - 2 by omega]
    rcases Nat.le_total (X n m (n-2)).1 (X n m (n-2)).2 with h | h
    · refine ⟨0, by omega, ?_⟩
      simp only [M_zero, Nat.mul_zero]; rw [e.1]; omega
    · refine ⟨1, by omega, ?_⟩
      simp only []; rw [e.2.2.2]; omega
  obtain ⟨a, ha, hF⟩ := start
  obtain ⟨u, hu, hM⟩ := upper_words hn hg1 hgn hm hmn hg (V1 n m) a true 1 ha (by omega) (by omega) hF
  refine ⟨u, ⟨a, fun y hy => ?_⟩, hu⟩
  have h1 := run_lt hn hg1 hgn u y hy
  have := hM y hy
  simp only [Mem] at this
  split at this <;> omega

end Fam
