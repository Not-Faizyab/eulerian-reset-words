import FamS
/- Evaluation of the starting potential for n ≥ 2m+2. -/
namespace Fam
variable {m n g : Nat}

/-- cost of the stage whose left end sits at residue j (one less for j = 1) -/
def cost (n m j : Nat) : Nat :=
  if j = 0 then 0 else if j = 1 then 1 else if j ≤ m then 2*j
  else if j = n - m then 0 else if n - j < m then 2*(n-j)+2 else 2*m+2

theorem cds {j j' : Nat} (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n) (hj : 1 ≤ j) (hjn : j < n)
    (h : j' = j + m ∨ j' + n = j + m) :
    cd n (2*m+1) 0 = 2*m+1 ∧ cd n (2*m+1) 1 = 2*m ∧ cd n (2*m+1) (2*j'+1) = min (2*j) (2*n-2*j) ∧
    cd n (2*m+1) (2*j') = min (2*j-1) (2*n-2*j+1) ∧ cd n (2*m+2) 0 = 2*m+2 ∧ cd n (2*m+2) 1 = 2*m+1 ∧
    cd n (2*m+2) (2*j'+1) = min (2*j-1) (2*n-2*j+1) ∧ cd n (2*m+2) (2*j') = min (2*j-2) (2*n-2*j+2) := by
  unfold cd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- sign information carried from stage to stage -/
def Sg (m j x y : Nat) : Prop :=
  (j ≤ m ∧ x = y+1) ∨ (j = m+1 ∧ x = y) ∨ (m+1 < j ∧ y = x+1)

/-- first row of the table: 1 ≤ j ≤ m -/
theorem rowA {j x' y' x y t : Nat} (hj : 1 ≤ j) (hjm : j ≤ m)
    (hs : (t = 1 ∧ x' = y') ∨ (t = 0 ∧ ((j = 1 ∧ x' = y') ∨ (j ≠ 1 ∧ y' = x'+1))))
    (hx : x = 1 + min (min (x'+(2*m+1)) (y'+2*m)) (min (x'+2*j) (y'+(2*j-1))))
    (hy : y = 1 + min (min (x'+(2*m+2)) (y'+(2*m+1))) (min (x'+(2*j-1)) (y'+(2*j-2)))) (ht : j = 1 → t = 0) :
    x = y + 1 ∧ min x y + t = min x' y' + (if j = 1 then 1 else 2*j) := by
  split <;> constructor <;> omega

/-- middle rows: m < j < n-m; p, q, r are the three distances -/
theorem rowB {j p q r x' y' x y t : Nat} (hjm : m < j)
    (hp : 2*m+2 ≤ p) (hq : 2*m+1 ≤ q) (hq2 : j ≠ m+1 → 2*m+3 ≤ q) (hr : 2*m ≤ r) (hr2 : j ≠ m+1 → 2*m+2 ≤ r)
    (hq3 : j = m+1 → q = 2*m+1) (hr3 : j = m+1 → r = 2*m)
    (hs : (t = 1 ∧ x' = y') ∨ (t = 0 ∧ y' = x'+1))
    (hx : x = 1 + min (min (x'+(2*m+1)) (y'+2*m)) (min (x'+p) (y'+q)))
    (hy : y = 1 + min (min (x'+(2*m+2)) (y'+(2*m+1))) (min (x'+q) (y'+r))) :
    ((j = m+1 ∧ x = y) ∨ (m+1 < j ∧ y = x+1)) ∧ min x y + t = min x' y' + (2*m+2) := by
  constructor <;> omega

/-- last row: j = n-i with 1 ≤ i < m -/
theorem rowC {i x' y' x y : Nat} (_ : 1 ≤ i) (him : i < m) (hs : x' = y'+1)
    (hx : x = 1 + min (min (x'+(2*m+1)) (y'+2*m)) (min (x'+2*i) (y'+(2*i+1))))
    (hy : y = 1 + min (min (x'+(2*m+2)) (y'+(2*m+1))) (min (x'+(2*i+1)) (y'+(2*i+2)))) :
    y = x + 1 ∧ min x y = min x' y' + (2*i+2) := by
  constructor <;> omega

/-- one stage of the recursion (Lemma 10 of the paper) -/
theorem stage {j j' : Nat} (p : Nat × Nat) (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n) (hj : 1 ≤ j) (hjn : j < n)
    (hjm : j ≠ n - m) (h : j' = j + m ∨ j' + n = j + m) (hj' : j' < n) (t : Nat)
    (hs : (t = 1 ∧ p.1 = p.2 ∧ j' = n - m) ∨ (t = 0 ∧ j' ≠ n - m ∧ 1 ≤ j' ∧ Sg m j' p.1 p.2)) :
    Sg m j (1 + Fv n j' p (2*m+1)) (1 + Fv n j' p (2*m+2)) ∧
    min (1 + Fv n j' p (2*m+1)) (1 + Fv n j' p (2*m+2)) + t = min p.1 p.2 + cost n m j := by
  -- sign of the previous stage, row by row
  have sA : j ≤ m → (t = 1 ∧ p.1 = p.2) ∨ (t = 0 ∧ ((j = 1 ∧ p.1 = p.2) ∨ (j ≠ 1 ∧ p.2 = p.1+1))) := by
    unfold Sg at hs; omega
  have sB : m < j → ¬ n - j < m → (t = 1 ∧ p.1 = p.2) ∨ (t = 0 ∧ p.2 = p.1+1) := by
    unfold Sg at hs; omega
  have sC : m < j → n - j < m → t = 0 ∧ p.1 = p.2+1 := by
    unfold Sg at hs; omega
  have sT : j = 1 → t = 0 := by omega
  clear hs
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := cds hm hmn hj hjn h
  clear h
  have hx : 1 + Fv n j' p (2*m+1) = 1 + min (min (p.1+(2*m+1)) (p.2+2*m))
      (min (p.1+min (2*j) (2*n-2*j)) (p.2+min (2*j-1) (2*n-2*j+1))) := by unfold Fv; rw [c1, c2, c3, c4]
  have hy : 1 + Fv n j' p (2*m+2) = 1 + min (min (p.1+(2*m+2)) (p.2+(2*m+1)))
      (min (p.1+min (2*j-1) (2*n-2*j+1)) (p.2+min (2*j-2) (2*n-2*j+2))) := by unfold Fv; rw [c5, c6, c7, c8]
  clear c1 c2 c3 c4 c5 c6 c7 c8
  generalize 1 + Fv n j' p (2*m+1) = x at hx ⊢
  generalize 1 + Fv n j' p (2*m+2) = y at hy ⊢
  by_cases hA : j ≤ m
  · rw [show min (2*j) (2*n-2*j) = 2*j by clear hx hy; omega,
      show min (2*j-1) (2*n-2*j+1) = 2*j-1 by clear hx hy; omega] at hx
    rw [show min (2*j-1) (2*n-2*j+1) = 2*j-1 by clear hx hy; omega,
      show min (2*j-2) (2*n-2*j+2) = 2*j-2 by clear hx hy; omega] at hy
    have r := rowA (t := t) hj hA (sA hA) hx hy sT
    have c : cost n m j = if j = 1 then 1 else 2*j := by
      clear r hx hy; unfold cost; (repeat' split) <;> omega
    exact ⟨Or.inl ⟨hA, r.1⟩, by rw [c]; exact r.2⟩
  · by_cases hC : n - j < m
    · obtain ⟨i, hi⟩ : ∃ i, n = j + i := ⟨n - j, by clear hx hy; omega⟩
      rw [show min (2*j) (2*n-2*j) = 2*i by clear hx hy; omega,
        show min (2*j-1) (2*n-2*j+1) = 2*i+1 by clear hx hy; omega] at hx
      rw [show min (2*j-1) (2*n-2*j+1) = 2*i+1 by clear hx hy; omega,
        show min (2*j-2) (2*n-2*j+2) = 2*i+2 by clear hx hy; omega] at hy
      have q := sC (Nat.lt_of_not_le hA) hC
      have r := rowC (m := m) (i := i) (by clear hx hy; omega) (by clear hx hy; omega) q.2 hx hy
      have c : cost n m j = 2*i+2 := by
        clear r hx hy; unfold cost; (repeat' split) <;> omega
      exact ⟨Or.inr (Or.inr ⟨by clear r hx hy; omega, r.1⟩), by rw [c, q.1]; exact r.2⟩
    · have r := rowB (m := m) (j := j) (t := t) (by clear hx hy; omega) (by clear hx hy; omega)
        (by clear hx hy; omega) (by clear hx hy; omega) (by clear hx hy; omega) (by clear hx hy; omega)
        (by clear hx hy; omega) (by clear hx hy; omega) (sB (Nat.lt_of_not_le hA) hC) hx hy
      have c : cost n m j = 2*m+2 := by
        clear r hx hy; unfold cost; (repeat' split) <;> omega
      exact ⟨Or.inr r.1, by rw [c]; exact r.2⟩

/-- sum of all stages, bottom to top -/
theorem stages (hn : 4 ≤ n) (hm : 1 ≤ m) (hmn : 2*m+2 ≤ n) (hg : (g*m+1) % n = 0) :
    ∀ e, e + 1 ≤ n - 2 →
      Sg m (M m n (n-2-e)) (X n m (e+1)).1 (X n m (e+1)).2 ∧
      min (X n m (e+1)).1 (X n m (e+1)).2 = S (fun i => cost n m (M m n (n-2-i))) (e+1) := by
  have last : M m n (n-1) = n - m := by
    have := M_succ (m := m) (n := n) (k := n-1) hn (by omega)
    rw [show n - 1 + 1 = n by omega, M_n] at this
    have := M_lt (m := m) (a := n-1) hn; omega
  have ne : ∀ k, 1 ≤ k → k ≤ n - 2 → 1 ≤ M m n k ∧ M m n k ≠ n - m := fun k h1 h2 =>
    ⟨M_pos hn hg (by omega) (by omega), fun h => by
      have := M_inj hn hg (a := k) (b := n-1) (by omega) (by omega) (h.trans last.symm); omega⟩
  intro e
  induction e with
  | zero =>
    intro _
    have a := ne (n-2) (by omega) (by omega)
    have b := M_succ (m := m) (n := n) (k := n-2) hn (by omega)
    rw [show n - 2 + 1 = n - 1 by omega] at b
    have r := stage (n := n) (j := M m n (n-2)) (j' := M m n (n-1)) (1, 1) hm hmn a.1 (M_lt hn) a.2 b (M_lt hn) 1
      (Or.inl ⟨rfl, rfl, last⟩)
    have hX : X n m (0+1) = (1 + Fv n (M m n (n-1)) (1,1) (2*m+1), 1 + Fv n (M m n (n-1)) (1,1) (2*m+2)) := by
      simp only [X, Nat.sub_zero]
    rw [hX]
    refine ⟨r.1, ?_⟩
    have := r.2
    simp only [S, Nat.sub_zero] at this ⊢
    omega
  | succ e ih =>
    intro he
    obtain ⟨i1, i2⟩ := ih (by omega)
    have a := ne (n-2-(e+1)) (by omega) (by omega)
    have a' := ne (n-2-e) (by omega) (by omega)
    have b := M_succ (m := m) (n := n) (k := n-2-(e+1)) hn (by omega)
    rw [show n - 2 - (e+1) + 1 = n - 2 - e by omega] at b
    have r := stage (n := n) (j := M m n (n-2-(e+1))) (j' := M m n (n-2-e)) (X n m (e+1)) hm hmn a.1
      (M_lt hn) a.2 b (M_lt hn) 0 (Or.inr ⟨rfl, a'.2, a'.1, i1⟩)
    have hX : X n m (e+1+1) = (1 + Fv n (M m n (n-2-e)) (X n m (e+1)) (2*m+1),
        1 + Fv n (M m n (n-2-e)) (X n m (e+1)) (2*m+2)) := by
      rw [show n - 2 - e = n - 1 - (e+1) by omega]; rfl
    rw [hX]
    refine ⟨r.1, ?_⟩
    have h2 := r.2
    rw [Nat.add_zero, i2] at h2
    exact h2

end Fam
