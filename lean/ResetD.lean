import ResetC
namespace ResetOdd

/-- values of `dst` just after an extension at the left end -/
theorem dst_vals2 {m k : Nat} (hm : 2 ≤ m) (hk : 2 ≤ k) (hkn : k < 2*m+1) :
    (k = 2*m → dst (2*m+1) k (2*m+1-k) = 0 ∧ dst (2*m+1) k (2*m+2-k) = 1) ∧
    (k < 2*m → k % 2 = 1 → dst (2*m+1) k (2*(2*m+1)-k) = k+1 ∧ dst (2*m+1) k (2*(2*m+1)+1-k) = k) ∧
    (k < 2*m → k % 2 = 0 → dst (2*m+1) k (2*m+1-k) = 2*m+1-k ∧ dst (2*m+1) k (2*m+2-k) = 2*m+2-k) := by
  refine ⟨fun h => ?_, fun h p => ?_, fun h p => ?_⟩
  · subst h
    simp only [dst, if_true]
    refine ⟨?_, ?_⟩ <;> simp only [cd] <;> omega
  · simp only [dst, if_neg (show ¬ k + 1 = 2*m+1 by omega), if_pos p]
    refine ⟨?_, ?_⟩ <;> simp only [cd] <;> omega
  · simp only [dst, if_neg (show ¬ k + 1 = 2*m+1 by omega), if_neg (show ¬ k % 2 = 1 by omega)]
    refine ⟨?_, ?_⟩ <;> simp only [cd] <;> omega

/-- the letter that extends the arc when the walker stands at an end -/
def ext (n a : Nat) (e : Bool) : Bool :=
  match e with
  | true => decide (a ≠ 0)
  | false => decide (a + 1 = n)

theorem nxt_ext_k {n a k : Nat} {e : Bool} (ha : a < n) (hk : 1 ≤ k) (hkn : k < n)
    (h : Aligned n a e k) : (nxt n (ext n a e) a e k).2.2 = k + 1 := by
  cases e <;> simp only [Aligned] at h
  · by_cases q : a + 1 = n
    · rw [show ext n a false = true from decide_eq_true q]
      simp only [nxt, if_pos q]
    · rw [show ext n a false = false from decide_eq_false q]
      simp only [nxt, if_pos (show a + 1 = k by omega)]
  · by_cases q : a = 0
    · rw [show ext n a true = false from decide_eq_false (by omega)]
      simp only [nxt, if_pos q]
    · rw [show ext n a true = true from decide_eq_true q]
      simp only [nxt, if_pos (show a = k by omega)]

theorem nxt_shr_k {n a k : Nat} {e : Bool} (ha : a < n) (hk : 1 ≤ k) (hkn : k < n)
    (h : Aligned n a e k) : (nxt n (!ext n a e) a e k).2.2 = k - 1 := by
  cases e <;> simp only [Aligned] at h
  · by_cases q : a + 1 = n
    · rw [show ext n a false = true from decide_eq_true q]
      simp only [Bool.not_true, nxt, if_neg (show ¬ a + 1 = k by omega), if_pos q]
    · rw [show ext n a false = false from decide_eq_false q]
      simp only [Bool.not_false, nxt, if_neg q, if_pos (show a + 1 = k by omega)]
  · by_cases q : a = 0
    · rw [show ext n a true = false from decide_eq_false (by omega)]
      simp only [Bool.not_false, nxt, if_neg (show ¬ a = k by omega), if_pos q]
    · rw [show ext n a true = true from decide_eq_true q]
      simp only [Bool.not_true, nxt, if_neg q, if_pos (show a = k by omega)]

/-- standing at an end, the distance part is at most 1 -/
theorem dst_aligned {m a k : Nat} {e : Bool} (hm : 2 ≤ m) (ha : a < 2*m+1) (hk : 1 ≤ k)
    (hkn : k < 2*m+1) (h : Aligned (2*m+1) a e k) : dst (2*m+1) k (pos (2*m+1) a e) ≤ 1 := by
  obtain ⟨A, B, C⟩ := dst_vals hm hk hkn
  have t : pos (2*m+1) a e = 2*(2*m+1) ∨ pos (2*m+1) a e = 1 ∨
      (k % 2 = 1 ∧ (pos (2*m+1) a e = 2*m+1-k ∨ pos (2*m+1) a e = 2*m+2-k)) ∨
      (k % 2 = 0 ∧ (pos (2*m+1) a e = 2*(2*m+1)-k ∨ pos (2*m+1) a e = 2*(2*m+1)+1-k)) := by
    cases e <;> simp only [Aligned] at h <;> simp only [pos] <;> split <;> omega
  rcases Nat.lt_or_ge k (2*m) with q | q
  · rcases Nat.mod_two_eq_zero_or_one k with p | p
    · have := C q p
      rcases t with t | t | ⟨_, t | t⟩ | ⟨_, t | t⟩ <;> rw [t] <;> omega
    · have := B q p
      rcases t with t | t | ⟨_, t | t⟩ | ⟨_, t | t⟩ <;> rw [t] <;> omega
  · have q : k = 2*m := by omega
    have := A q
    rcases t with t | t | ⟨_, t | t⟩ | ⟨_, t | t⟩
    · rw [t]; omega
    · rw [t]; omega
    · omega
    · omega
    · rw [t, show 2*(2*m+1)-k = 2*m+2 by omega]; omega
    · rw [t, show 2*(2*m+1)+1-k = 2*m+3 by omega]; omega

/-- shrinking the arc never helps -/
theorem phi_shr {m a k a' : Nat} {e e' : Bool} (hm : 2 ≤ m) (ha : a < 2*m+1) (hk : 2 ≤ k)
    (hkn : k < 2*m+1) (h : Aligned (2*m+1) a e k) : Phi m a e k ≤ Phi m a' e' (k-1) + 1 := by
  have d := dst_aligned hm ha (by omega) hkn h
  have v := V_facts (m := m) (k := k-1) hm (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega] at v
  unfold Phi; omega

end ResetOdd
