import ResetB
namespace ResetOdd

/-- values of `dst` at the ends of the arc and just after an extension -/
theorem dst_vals {m k : Nat} (hm : 2 ≤ m) (hk : 1 ≤ k) (hkn : k < 2*m+1) :
    (k = 2*m → dst (2*m+1) k (2*(2*m+1)) = 0 ∧ dst (2*m+1) k 1 = 0 ∧
        dst (2*m+1) k (2*m+2) = 0 ∧ dst (2*m+1) k (2*m+3) = 0 ∧
        dst (2*m+1) k (2*m+1) = 1 ∧ dst (2*m+1) k (2*m+2) = 0) ∧
    (k < 2*m → k % 2 = 1 → dst (2*m+1) k (2*(2*m+1)) = 1 ∧ dst (2*m+1) k 1 = 0 ∧
        dst (2*m+1) k (2*m+1-k) = 0 ∧ dst (2*m+1) k (2*m+2-k) = 1 ∧
        dst (2*m+1) k (2*m+1) = k ∧ dst (2*m+1) k (2*m+2) = k+1) ∧
    (k < 2*m → k % 2 = 0 → dst (2*m+1) k (2*(2*m+1)) = 0 ∧ dst (2*m+1) k 1 = 1 ∧
        dst (2*m+1) k (2*(2*m+1)-k) = 1 ∧ dst (2*m+1) k (2*(2*m+1)+1-k) = 0 ∧
        dst (2*m+1) k (2*m+1) = 2*m+2-k ∧ dst (2*m+1) k (2*m+2) = 2*m+1-k) := by
  refine ⟨fun h => ?_, fun h p => ?_, fun h p => ?_⟩
  · subst h
    simp only [dst, if_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cd] <;> omega
  · simp only [dst, if_neg (show ¬ k + 1 = 2*m+1 by omega), if_pos p]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cd] <;> omega
  · simp only [dst, if_neg (show ¬ k + 1 = 2*m+1 by omega), if_neg (show ¬ k % 2 = 1 by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [cd] <;> omega

end ResetOdd
