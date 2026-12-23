import FamA
import FamS
/- Every B(n,g) with g*m ≡ -1 (mod n) is Eulerian. -/
namespace Fam
variable {m n g : Nat}

/-- every state has exactly two incoming arrows -/
theorem indegree_two (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) {x : Nat} (hx : x < n) :
    ∃ p₁ p₂ : Bool × Nat, p₁ ≠ p₂ ∧
      ∀ p : Bool × Nat, (p.2 < n ∧ step n g p.1 p.2 = x) ↔ (p = p₁ ∨ p = p₂) := by
  have key : ∀ (l : Bool) (y : Nat), (y < n ∧ step n g l y = x) ↔
      ((l = false ∧ y < n ∧ ((y ≤ 1 ∧ x = 0) ∨ (2 ≤ y ∧ x + y = n + 1))) ∨
       (l = true ∧ y < n ∧ ((x = 1 ∧ ((g = 1 ∧ y = 0) ∨ y = n + 1 - g ∨ y = n - g)) ∨
         (2 ≤ x ∧ (x + y = n + 1 - g ∨ x + y = 2*n + 1 - g))))) := by
    intro l y
    by_cases hy : y < n
    · cases l
      · simp only [step]; rw [stepC_eq hn hy]; split <;> simp <;> omega
      · simp only [step]; rw [stepD_eq hn hg1 hgn hy]; (repeat' split) <;> simp <;> omega
    · simp [hy]
  have fin : ∀ p₁ p₂ : Bool × Nat, p₁ ≠ p₂ →
      (∀ (l : Bool) (y : Nat), (y < n ∧ step n g l y = x) ↔ ((l, y) = p₁ ∨ (l, y) = p₂)) →
      ∃ p₁ p₂ : Bool × Nat, p₁ ≠ p₂ ∧
        ∀ p : Bool × Nat, (p.2 < n ∧ step n g p.1 p.2 = x) ↔ (p = p₁ ∨ p = p₂) :=
    fun p₁ p₂ h h' => ⟨p₁, p₂, h, fun p => h' p.1 p.2⟩
  by_cases h0 : x = 0
  · refine fin (false, 0) (false, 1) (by simp) fun l y => ?_
    rw [key]; cases l <;> simp <;> omega
  · by_cases h1 : x = 1
    · by_cases hg : g = 1
      · refine fin (true, 0) (true, n-1) (by simp; omega) fun l y => ?_
        rw [key]; cases l <;> simp <;> omega
      · refine fin (true, n+1-g) (true, n-g) (by simp; omega) fun l y => ?_
        rw [key]; cases l <;> simp <;> omega
    · by_cases h2 : x ≤ n + 1 - g
      · by_cases h3 : g = 1 ∧ x = n
        · omega
        · refine fin (false, n+1-x) (true, n+1-g-x) (by simp) fun l y => ?_
          rw [key]; cases l <;> simp <;> omega
      · refine fin (false, n+1-x) (true, 2*n+1-g-x) (by simp) fun l y => ?_
        rw [key]; cases l <;> simp <;> omega

/-- counting arrows: a sum over all arrows sees every state twice -/
theorem arrows (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (f : Nat → Nat) :
    S (fun y => f (step n g false y) + f (step n g true y)) n = S (fun x => f x + f x) n := by
  have open_ : ∀ l, S (fun y => f (step n g l y)) n =
      S (fun v => S (fun y => if v = step n g l y then f v else 0) n) n := by
    intro l
    rw [← S_comm (fun y v => if v = step n g l y then f v else 0)]
    exact S_congr fun y hy => by rw [S_point, if_pos (step_lt hn hg1 hgn l hy)]
  rw [S_add, open_, open_, ← S_add]
  refine S_congr fun v hv => ?_
  obtain ⟨⟨l1, y1⟩, ⟨l2, y2⟩, hne, H⟩ := indegree_two hn hg1 hgn hv
  have b1 := ((H (l1, y1)).2 (Or.inl rfl)).1
  have b2 := ((H (l2, y2)).2 (Or.inr rfl)).1
  have e : ∀ l, S (fun y => if v = step n g l y then f v else 0) n =
      (if l = l1 then f v else 0) + (if l = l2 then f v else 0) := by
    intro l
    have : S (fun y => if v = step n g l y then f v else 0) n =
        S (fun y => (if y = y1 then (if l = l1 then f v else 0) else 0) +
          (if y = y2 then (if l = l2 then f v else 0) else 0)) n := by
      refine S_congr fun y hy => ?_
      have h := H (l, y)
      simp only [Prod.mk.injEq] at h
      by_cases q : step n g l y = v
      · rw [if_pos q.symm]
        rcases h.1 ⟨hy, q⟩ with ⟨a, b⟩ | ⟨a, b⟩
        · subst a; subst b
          by_cases c : y = y2
          · subst c
            have : l ≠ l2 := fun h => hne (by rw [h])
            simp [this]
          · simp [c]
        · subst a; subst b
          by_cases c : y = y1
          · subst c
            have : l ≠ l1 := fun h => hne (by rw [h])
            simp [this]
          · simp [c]
      · rw [if_neg (fun h => q h.symm)]
        by_cases c1 : y = y1
        · have d1 : l ≠ l1 := fun d => q (h.2 (Or.inl ⟨d, c1⟩)).2
          by_cases c2 : y = y2
          · have d2 : l ≠ l2 := fun d => q (h.2 (Or.inr ⟨d, c2⟩)).2
            simp [d1, d2]
          · simp [d1, c2]
        · by_cases c2 : y = y2
          · have d2 : l ≠ l2 := fun d => q (h.2 (Or.inr ⟨d, c2⟩)).2
            simp [c1, d2]
          · simp [c1, c2]
    rw [this, S_add, S_point (fun _ => if l = l1 then f v else 0),
      S_point (fun _ => if l = l2 then f v else 0), if_pos b1, if_pos b2]
  rw [e, e]
  cases l1 <;> cases l2 <;> simp

/-- a set of states that no arrow leaves is also a set that no arrow enters -/
theorem closed_compl (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) (P : Nat → Prop)
    (hP : ∀ y l, y < n → P y → P (step n g l y)) :
    ∀ y l, y < n → P (step n g l y) → P y := by
  classical
  have le : ∀ y, y < n → (if P y then 1 else 0) + (if P y then 1 else 0) ≤
      (if P (step n g false y) then 1 else 0) + (if P (step n g true y) then 1 else 0) := by
    intro y hy
    by_cases h : P y
    · rw [if_pos h, if_pos (hP y false hy h), if_pos (hP y true hy h)]; exact Nat.le_refl _
    · rw [if_neg h]; exact Nat.zero_le _
  have eq := S_eq le (arrows hn hg1 hgn (fun x => if P x then 1 else 0)).symm
  intro y l hy h
  have := eq y hy
  by_cases q : P y
  · exact q
  · simp only [if_neg q] at this
    cases l
    · rw [if_pos h] at this; omega
    · rw [if_pos h] at this; omega

/-- a balanced automaton with a reset word is strongly connected -/
theorem strongly_connected (hn : 4 ≤ n) (hg1 : 1 ≤ g) (hgn : g < n) {w : List Bool}
    (hw : Resets n g w) {x y : Nat} (hx : x < n) (hy : y < n) : Reach n g x y := by
  have back := closed_compl hn hg1 hgn (Reach n g x) (by
    rintro z l _ ⟨u, hu⟩
    exact ⟨u ++ [l], by rw [run_append, hu]; rfl⟩)
  have back' : ∀ (u : List Bool) (z : Nat), z < n → Reach n g x (run n g u z) → Reach n g x z := by
    intro u
    induction u with
    | nil => intro z _ h; exact h
    | cons l u ih => intro z hz h; exact back z l hz (ih _ (step_lt hn hg1 hgn l hz) h)
  obtain ⟨q, hq⟩ := hw
  exact back' w y hy ⟨w, by rw [hq x hx, hq y hy]⟩

end Fam
