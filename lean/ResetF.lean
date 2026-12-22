import ResetE
namespace ResetOdd

/-- One letter lowers the potential by at most 1. -/
theorem lower_step {m a k : Nat} {e l : Bool} (hm : 2 ≤ m) (ha : a < 2*m+1) (hk : 1 ≤ k)
    (hkn : k < 2*m+1) :
    ((nxt (2*m+1) l a e k).2.2 = 2*m+1 ∧ Phi m a e k ≤ 1) ∨ (nxt (2*m+1) l a e k).2.2 = 0 ∨
    (1 ≤ (nxt (2*m+1) l a e k).2.2 ∧ (nxt (2*m+1) l a e k).2.2 < 2*m+1 ∧
      Phi m a e k ≤ Phi m (nxt (2*m+1) l a e k).1 (nxt (2*m+1) l a e k).2.1
        (nxt (2*m+1) l a e k).2.2 + 1) := by
  by_cases h : Aligned (2*m+1) a e k
  · by_cases hl : l = ext (2*m+1) a e
    · subst hl
      have kk := nxt_ext_k (n := 2*m+1) ha hk hkn h
      by_cases q : k = 2*m
      · subst q
        exact Or.inl ⟨by rw [kk], Nat.le_of_eq (phi_full hm ha h)⟩
      · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
        rw [kk]; exact Nat.le_of_eq (phi_ext hm ha hk (by omega) h)
    · have hl : l = !ext (2*m+1) a e := by
        cases l <;> cases h' : ext (2*m+1) a e <;> simp_all
      subst hl
      have kk := nxt_shr_k (n := 2*m+1) ha hk hkn h
      by_cases q : k = 1
      · exact Or.inr (Or.inl (by omega))
      · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
        rw [kk]; exact phi_shr hm ha (by omega) hkn h
  · obtain ⟨h1, h2⟩ := nxt_free (l := l) (n := 2*m+1) (by omega) (by omega) ha h
    refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    unfold Phi; rw [h1, h2]
    have p := pos_range (n := 2*m+1) (a := a) (e := e) ha
    have d1 := dst_tp (n := 2*m+1) (k := k) (by omega) p.1 p.2 hk hkn
    have d2 := dst_tm (n := 2*m+1) (k := k) (by omega) p.1 p.2 hk hkn
    split <;> omega

/-- Some letter lowers the potential by exactly 1. -/
theorem upper_step {m a k : Nat} {e : Bool} (hm : 2 ≤ m) (ha : a < 2*m+1) (hk : 1 ≤ k)
    (hkn : k < 2*m+1) : ∃ l,
    ((nxt (2*m+1) l a e k).2.2 = 2*m+1 ∧ Phi m a e k = 1) ∨
    (1 ≤ (nxt (2*m+1) l a e k).2.2 ∧ (nxt (2*m+1) l a e k).2.2 < 2*m+1 ∧
      Phi m a e k = Phi m (nxt (2*m+1) l a e k).1 (nxt (2*m+1) l a e k).2.1
        (nxt (2*m+1) l a e k).2.2 + 1) := by
  by_cases h : Aligned (2*m+1) a e k
  · refine ⟨ext (2*m+1) a e, ?_⟩
    have kk := nxt_ext_k (n := 2*m+1) ha hk hkn h
    by_cases q : k = 2*m
    · subst q
      exact Or.inl ⟨by rw [kk], phi_full hm ha h⟩
    · refine Or.inr ⟨by omega, by omega, ?_⟩
      rw [kk]; exact phi_ext hm ha hk (by omega) h
  · have p := pos_range (n := 2*m+1) (a := a) (e := e) ha
    have z : dst (2*m+1) k (pos (2*m+1) a e) ≠ 0 := by
      intro z
      apply h
      have t : k = 2*m ∨ (k < 2*m ∧ k % 2 = 1) ∨ (k < 2*m ∧ k % 2 = 0) := by omega
      rcases t with t | ⟨t, t'⟩ | ⟨t, t'⟩
      · simp only [dst, if_pos (show k + 1 = 2*m+1 by omega)] at z
        cases e <;> simp only [pos, Aligned, cd] at * <;> split at z <;> omega
      · simp only [dst, if_neg (show ¬ k + 1 = 2*m+1 by omega), if_pos t'] at z
        cases e <;> simp only [pos, Aligned, cd] at * <;> split at z <;> omega
      · simp only [dst, if_neg (show ¬ k + 1 = 2*m+1 by omega),
          if_neg (show ¬ k % 2 = 1 by omega)] at z
        cases e <;> simp only [pos, Aligned, cd] at * <;> split at z <;> omega
    rcases dst_desc (n := 2*m+1) (k := k) (by omega) p.1 p.2 hk hkn z with d | d
    · refine ⟨!e, Or.inr ?_⟩
      obtain ⟨h1, h2⟩ := nxt_free (l := !e) (n := 2*m+1) (by omega) (by omega) ha h
      rw [if_neg (by cases e <;> simp)] at h2
      refine ⟨by omega, by omega, ?_⟩
      unfold Phi; rw [h1, h2]; omega
    · refine ⟨e, Or.inr ?_⟩
      obtain ⟨h1, h2⟩ := nxt_free (l := e) (n := 2*m+1) (by omega) (by omega) ha h
      rw [if_pos rfl] at h2
      refine ⟨by omega, by omega, ?_⟩
      unfold Phi; rw [h1, h2]; omega

/-! ### From single letters to words -/

theorem mem_full {n a y : Nat} {e : Bool} (ha : a < n) (hy : y < n) : Mem n a e n y := by
  cases e <;> simp only [Mem] <;> split <;> omega
theorem mem_empty {n a y : Nat} {e : Bool} : ¬ Mem n a e 0 y := by
  cases e <;> simp only [Mem] <;> split <;> omega
theorem mem_proper {n a k : Nat} {e : Bool} (ha : a < n) (hk : k < n) : ∃ y, y < n ∧ ¬ Mem n a e k y := by
  cases e
  · refine ⟨if a = 0 then n - 1 else n - 1 - a, ?_, ?_⟩
    · split <;> omega
    · simp only [Mem]; split <;> split <;> omega
  · refine ⟨if a + 1 = n then 0 else a + 1, ?_, ?_⟩
    · split <;> omega
    · simp only [Mem]; split <;> split <;> omega

theorem phi_start {m a : Nat} {e : Bool} : V m 1 ≤ Phi m a e 1 := Nat.le_add_right _ _

/-- states sent to `q` by `w`: empty, or an arc of high potential, or `w` is already long -/
theorem lower_words {m : Nat} (hm : 2 ≤ m) {q : Nat} (hq : q < 2*m+1) (w : List Bool) :
    V m 1 ≤ w.length ∨ (∀ y, y < 2*m+1 → run (2*m+1) w y ≠ q) ∨
    ∃ a e k, a < 2*m+1 ∧ 1 ≤ k ∧ k < 2*m+1 ∧ V m 1 ≤ Phi m a e k + w.length ∧
      ∀ y, y < 2*m+1 → (run (2*m+1) w y = q ↔ Mem (2*m+1) a e k y) := by
  induction w with
  | nil =>
    refine Or.inr (Or.inr ⟨q, true, 1, hq, by omega, by omega, phi_start, fun y hy => ?_⟩)
    simp only [run, Mem]; split <;> omega
  | cons l w ih =>
    rcases ih with ih | ih | ⟨a, e, k, ha, hk, hkn, hP, hM⟩
    · left; simp only [List.length_cons]; omega
    · right; left; intro y hy; exact ih _ (step_lt (by omega) l hy)
    · have hs := lower_step (l := l) (e := e) hm ha hk hkn
      have hlt := (nxt_lt (l := l) (e := e) (n := 2*m+1) (by omega) ha hk hkn).1
      have hM' : ∀ y, y < 2*m+1 → (run (2*m+1) (l :: w) y = q ↔
          Mem (2*m+1) (nxt (2*m+1) l a e k).1 (nxt (2*m+1) l a e k).2.1 (nxt (2*m+1) l a e k).2.2 y) :=
        fun y hy => (hM _ (step_lt (by omega) l hy)).trans (mem_nxt (by omega) ha hk hkn hy)
      rcases hs with ⟨_, h⟩ | h | ⟨h1, h2, h3⟩
      · left; simp only [List.length_cons]; omega
      · right; left; intro y hy hh
        have := (hM' y hy).1 hh
        rw [h] at this; exact mem_empty this
      · refine Or.inr (Or.inr ⟨_, _, _, hlt, h1, h2, ?_, hM'⟩)
        simp only [List.length_cons]; omega

theorem upper_words {m : Nat} (hm : 2 ≤ m) : ∀ (N a : Nat) (e : Bool) (k : Nat), a < 2*m+1 → 1 ≤ k →
    k < 2*m+1 → Phi m a e k = N → ∃ u : List Bool, u.length = N ∧
      ∀ y, y < 2*m+1 → Mem (2*m+1) a e k (run (2*m+1) u y) := by
  intro N
  induction N with
  | zero =>
    intro a e k ha hk hkn h
    obtain ⟨l, h' | h'⟩ := upper_step (e := e) hm ha hk hkn <;> omega
  | succ N ih =>
    intro a e k ha hk hkn h
    obtain ⟨l, h' | h'⟩ := upper_step (e := e) hm ha hk hkn
    · have hlt := (nxt_lt (l := l) (e := e) (n := 2*m+1) (by omega) ha hk hkn).1
      refine ⟨[l], by simp; omega, fun y hy => ?_⟩
      refine (mem_nxt (by omega) ha hk hkn hy).2 ?_
      rw [h'.1]; exact mem_full hlt hy
    · have hlt := (nxt_lt (l := l) (e := e) (n := 2*m+1) (by omega) ha hk hkn).1
      have hN : Phi m (nxt (2*m+1) l a e k).1 (nxt (2*m+1) l a e k).2.1 (nxt (2*m+1) l a e k).2.2 = N := by
        have := h'.2.2; omega
      obtain ⟨u, hu, hM⟩ := ih _ _ _ hlt h'.1 h'.2.1 hN
      refine ⟨u ++ [l], by simp [hu], fun y hy => ?_⟩
      rw [run_append]
      have hr : ∀ (u : List Bool) y, y < 2*m+1 → run (2*m+1) u y < 2*m+1 := by
        intro u
        induction u with
        | nil => intro y hy; exact hy
        | cons l u ih => intro y hy; exact ih _ (step_lt (by omega) l hy)
      exact (mem_nxt (by omega) ha hk hkn (hr u y hy)).2 (hM y hy)

/-- **Lower bound**: every reset word has length at least (n²-5)/2, n = 2m+1. -/
theorem reset_length_ge {m : Nat} (hm : 2 ≤ m) (w : List Bool) (h : Resets (2*m+1) w) :
    (2*m+1)*(2*m+1) ≤ 2 * w.length + 5 := by
  obtain ⟨q, hq⟩ := h
  have hr : ∀ (u : List Bool) y, y < 2*m+1 → run (2*m+1) u y < 2*m+1 := by
    intro u
    induction u with
    | nil => intro y hy; exact hy
    | cons l u ih => intro y hy; exact ih _ (step_lt (by omega) l hy)
  have hq' : q < 2*m+1 := by have := hr w 0 (by omega); rwa [hq 0 (by omega)] at this
  have V1 := V_one hm
  rcases lower_words hm hq' w with h | h | ⟨a, e, k, ha, hk, hkn, _, hM⟩
  · omega
  · exact absurd (hq 0 (by omega)) (h 0 (by omega))
  · obtain ⟨y, hy, hn⟩ := mem_proper (e := e) ha hkn
    exact absurd ((hM y hy).1 (hq y hy)) hn

/-- **Upper bound**: a reset word of length exactly (n²-5)/2 exists. -/
theorem reset_length_attained {m : Nat} (hm : 2 ≤ m) :
    ∃ w, Resets (2*m+1) w ∧ 2 * w.length + 5 = (2*m+1)*(2*m+1) := by
  have hP : Phi m 1 true 1 = V m 1 := by
    have p : pos (2*m+1) 1 true = 2*m+1-1 := by simp [pos]
    obtain ⟨-, B, -⟩ := dst_vals (m := m) (k := 1) hm (by omega) (by omega)
    have := B (by omega) rfl
    unfold Phi; rw [p]; omega
  obtain ⟨u, hu, hM⟩ := upper_words hm (V m 1) 1 true 1 (by omega) (by omega) (by omega) hP
  refine ⟨u, ⟨1, fun y hy => ?_⟩, by rw [hu]; exact V_one hm⟩
  have hr : ∀ (u : List Bool) y, y < 2*m+1 → run (2*m+1) u y < 2*m+1 := by
    intro u
    induction u with
    | nil => intro y hy; exact hy
    | cons l u ih => intro y hy; exact ih _ (step_lt (by omega) l hy)
  have h1 := hr u y hy
  have := hM y hy
  simp only [Mem] at this
  split at this <;> omega

/-- Main theorem: for every m ≥ 2 the automaton with n = 2m+1 states is Eulerian (strongly
connected, every state has exactly two incoming arrows) and its shortest reset word has
length exactly (n²-5)/2. -/
theorem main {m : Nat} (hm : 2 ≤ m) :
    (∀ x y, x < 2*m+1 → y < 2*m+1 → Reach (2*m+1) x y) ∧
    (∀ x, x < 2*m+1 → ∃ p₁ p₂ : Bool × Nat, p₁ ≠ p₂ ∧
      ∀ p : Bool × Nat, (p.2 < 2*m+1 ∧ step (2*m+1) p.1 p.2 = x) ↔ (p = p₁ ∨ p = p₂)) ∧
    (∃ w, Resets (2*m+1) w ∧ 2 * w.length + 5 = (2*m+1)*(2*m+1)) ∧
    (∀ w, Resets (2*m+1) w → (2*m+1)*(2*m+1) ≤ 2 * w.length + 5) :=
  ⟨fun _ _ hx hy => strongly_connected hm hx hy, fun _ hx => indegree_two (by omega) hx,
    reset_length_attained hm, fun w h => reset_length_ge hm w h⟩

end ResetOdd

#print axioms ResetOdd.main
