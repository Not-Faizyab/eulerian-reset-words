import ResetA
namespace ResetOdd
/-! Neighbouring positions on the 2n-cycle, represented by 1..2n -/
def tp (n t : Nat) : Nat := if t = 2*n then 1 else t + 1
def tm (n t : Nat) : Nat := if t = 1 then 2*n else t - 1

theorem cd_tp {n t c : Nat} (hn : 5 ≤ n) (h1 : 1 ≤ t) (h2 : t ≤ 2*n) (hc : c ≤ 2*n) :
    cd n t c ≤ cd n (tp n t) c + 1 ∧ cd n (tp n t) c ≤ cd n t c + 1 := by
  unfold cd tp; split <;> omega
theorem cd_tm {n t c : Nat} (hn : 5 ≤ n) (h1 : 1 ≤ t) (h2 : t ≤ 2*n) (hc : c ≤ 2*n) :
    cd n t c ≤ cd n (tm n t) c + 1 ∧ cd n (tm n t) c ≤ cd n t c + 1 := by
  unfold cd tm; split <;> omega
theorem cd_desc {n t c : Nat} (hn : 5 ≤ n) (h1 : 1 ≤ t) (h2 : t ≤ 2*n) (hc : c ≤ 2*n)
    (h : cd n t c ≠ 0) : cd n t c = cd n (tp n t) c + 1 ∨ cd n t c = cd n (tm n t) c + 1 := by
  unfold cd tp tm at *; split <;> split <;> omega

theorem dst_tp {n k t : Nat} (hn : 5 ≤ n) (h1 : 1 ≤ t) (h2 : t ≤ 2*n) (hk : 1 ≤ k) (hkn : k < n) :
    dst n k t ≤ dst n k (tp n t) + 1 := by
  unfold dst
  have a := fun c hc => (cd_tp (c := c) hn h1 h2 hc).1
  split
  · have a1 := a 0 (by omega); have a2 := a 1 (by omega)
    have a3 := a (n+1) (by omega); have a4 := a (n+2) (by omega); omega
  · split
    · have a1 := a 1 (by omega); have a2 := a (n-k) (by omega); omega
    · have a1 := a 0 (by omega); have a2 := a (2*n+1-k) (by omega); omega
theorem dst_tm {n k t : Nat} (hn : 5 ≤ n) (h1 : 1 ≤ t) (h2 : t ≤ 2*n) (hk : 1 ≤ k) (hkn : k < n) :
    dst n k t ≤ dst n k (tm n t) + 1 := by
  unfold dst
  have a := fun c hc => (cd_tm (c := c) hn h1 h2 hc).1
  split
  · have a1 := a 0 (by omega); have a2 := a 1 (by omega)
    have a3 := a (n+1) (by omega); have a4 := a (n+2) (by omega); omega
  · split
    · have a1 := a 1 (by omega); have a2 := a (n-k) (by omega); omega
    · have a1 := a 0 (by omega); have a2 := a (2*n+1-k) (by omega); omega

theorem min_desc {p q p1 q1 p2 q2 : Nat} (ha : p ≠ 0 → p1 + 1 ≤ p ∨ p2 + 1 ≤ p)
    (hb : q ≠ 0 → q1 + 1 ≤ q ∨ q2 + 1 ≤ q) (h : min p q ≠ 0) :
    min p1 q1 + 1 ≤ min p q ∨ min p2 q2 + 1 ≤ min p q := by omega

theorem dst_desc {n k t : Nat} (hn : 5 ≤ n) (h1 : 1 ≤ t) (h2 : t ≤ 2*n) (hk : 1 ≤ k) (hkn : k < n)
    (h : dst n k t ≠ 0) :
    dst n k t = dst n k (tp n t) + 1 ∨ dst n k t = dst n k (tm n t) + 1 := by
  have p := dst_tp hn h1 h2 hk hkn
  have q := dst_tm hn h1 h2 hk hkn
  have H : dst n k (tp n t) + 1 ≤ dst n k t ∨ dst n k (tm n t) + 1 ≤ dst n k t := by
    clear p q
    have a : ∀ c, c ≤ 2*n → cd n t c ≠ 0 →
        cd n (tp n t) c + 1 ≤ cd n t c ∨ cd n (tm n t) c + 1 ≤ cd n t c := by
      intro c hc hh
      rcases cd_desc (c := c) hn h1 h2 hc hh with x | x
      · exact Or.inl (Nat.le_of_eq x.symm)
      · exact Or.inr (Nat.le_of_eq x.symm)
    by_cases hh : k + 1 = n
    · simp only [dst, if_pos hh] at h ⊢
      exact min_desc (min_desc (a 0 (by omega)) (a 1 (by omega)))
        (min_desc (a (n+1) (by omega)) (a (n+2) (by omega))) h
    · by_cases h3 : k % 2 = 1
      · simp only [dst, if_neg hh, if_pos h3] at h ⊢
        exact min_desc (a 1 (by omega)) (a (n-k) (by omega)) h
      · simp only [dst, if_neg hh, if_neg h3] at h ⊢
        exact min_desc (a 0 (by omega)) (a (2*n+1-k) (by omega)) h
  rcases H with x | x
  · left; exact Nat.le_antisymm p x
  · right; exact Nat.le_antisymm q x

theorem pos_range {n a : Nat} {e : Bool} (ha : a < n) : 1 ≤ pos n a e ∧ pos n a e ≤ 2*n := by
  cases e <;> simp only [pos] <;> split <;> omega

/-- the walker stands at an end of the arc -/
def Aligned (n a : Nat) (e : Bool) (k : Nat) : Prop :=
  match e with
  | true => a = 0 ∨ a = k
  | false => a + 1 = k ∨ a + 1 = n

/-- away from the ends the arc is unchanged and the walker moves by one -/
theorem nxt_free {n a k : Nat} {e l : Bool} (hn : 5 ≤ n) (ho : n % 2 = 1) (ha : a < n)
    (h : ¬ Aligned n a e k) :
    (nxt n l a e k).2.2 = k ∧
    pos n (nxt n l a e k).1 (nxt n l a e k).2.1 = if l = e then tm n (pos n a e) else tp n (pos n a e) := by
  cases l <;> cases e <;> simp only [Aligned, not_or] at h <;>
    simp only [nxt, if_neg h.1, if_neg h.2] <;> constructor <;> (repeat' split) <;>
    first
      | rfl
      | contradiction
      | (dsimp only [pos, tp, tm]; done)
      | (dsimp only [pos, tp, tm]; (repeat' split) <;> omega)

end ResetOdd
