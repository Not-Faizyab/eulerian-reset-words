import ResetD
namespace ResetOdd

/-- extending from the last-but-one size completes the set, at cost exactly 1 -/
theorem phi_full {m a : Nat} {e : Bool} (hm : 2 ≤ m) (ha : a < 2*m+1)
    (h : Aligned (2*m+1) a e (2*m)) : Phi m a e (2*m) = 1 := by
  obtain ⟨A, -, -⟩ := dst_vals (m := m) (k := 2*m) hm (by omega) (by omega)
  have A := A rfl
  have t : pos (2*m+1) a e = 2*(2*m+1) ∨ pos (2*m+1) a e = 1 ∨
      pos (2*m+1) a e = 2*m+2 ∨ pos (2*m+1) a e = 2*m+3 := by
    cases e <;> simp only [Aligned] at h <;> simp only [pos] <;> split <;> omega
  unfold Phi; rw [V_last]
  rcases t with t | t | t | t <;> rw [t] <;> omega

/-- every other extension lowers the potential by exactly 1 -/
theorem phi_ext {m a k : Nat} {e : Bool} (hm : 2 ≤ m) (ha : a < 2*m+1) (hk : 1 ≤ k)
    (hkn : k < 2*m) (h : Aligned (2*m+1) a e k) :
    Phi m a e k = Phi m (nxt (2*m+1) (ext (2*m+1) a e) a e k).1
      (nxt (2*m+1) (ext (2*m+1) a e) a e k).2.1 (k+1) + 1 := by
  obtain ⟨-, B, C⟩ := dst_vals (m := m) (k := k) hm hk (by omega)
  obtain ⟨A', B', C'⟩ := dst_vals (m := m) (k := k+1) hm (by omega) (by omega)
  obtain ⟨A2, B2, C2⟩ := dst_vals2 (m := m) (k := k+1) hm (by omega) (by omega)
  have v := V_facts hm hk hkn
  have B := B hkn
  have C := C hkn
  cases e <;> simp only [Aligned] at h
  · by_cases q : a + 1 = 2*m+1
    · -- right end, from the inner node
      have p1 : pos (2*m+1) a false = 1 := by simp only [pos]; split <;> omega
      have e1 : ext (2*m+1) a false = true := by simp [ext]; omega
      have e2 : nxt (2*m+1) true a false k = (2*m, true, k+1) := by simp [nxt, q]
      have p2 : pos (2*m+1) (2*m) true = 2*m+2 := by simp only [pos]; split <;> omega
      rw [e1, e2]; simp only [Phi]; rw [p1, p2]
      rcases v with ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩
      · have := B (by omega); have := A' v1; omega
      · have := B v2; have := C' v1 (by omega); omega
      · have := C v2; have := B' v1 (by omega); omega
    · -- left end, from the inner node
      have q2 : a + 1 = k := by omega
      have e1 : ext (2*m+1) a false = false := by simp [ext]; omega
      have e2 : nxt (2*m+1) false a false k = (k, true, k+1) := by simp [nxt, q2]
      rw [e1, e2]; simp only [Phi]
      rcases v with ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩
      · have p1 : pos (2*m+1) a false = 2*m+2-k := by simp only [pos]; split <;> omega
        have p2 : pos (2*m+1) k true = 2*m+2-(k+1) := by simp only [pos]; split <;> omega
        rw [p1, p2]; have := B (by omega); have := A2 v1; omega
      · have p1 : pos (2*m+1) a false = 2*m+2-k := by simp only [pos]; split <;> omega
        have p2 : pos (2*m+1) k true = 2*m+2-(k+1) := by simp only [pos]; split <;> omega
        rw [p1, p2]; have := B v2; have := C2 v1 (by omega); omega
      · have p1 : pos (2*m+1) a false = 2*(2*m+1)+1-k := by simp only [pos]; split <;> omega
        have p2 : pos (2*m+1) k true = 2*(2*m+1)+1-(k+1) := by simp only [pos]; split <;> omega
        rw [p1, p2]; have := C v2; have := B2 v1 (by omega); omega
  · by_cases q : a = 0
    · subst q
      have p1 : pos (2*m+1) 0 true = 2*(2*m+1) := by simp [pos]
      have e1 : ext (2*m+1) 0 true = false := by simp [ext]
      have e2 : nxt (2*m+1) false 0 true k = (0, false, k+1) := by simp [nxt]
      have p2 : pos (2*m+1) 0 false = 2*m+1 := by simp [pos]
      rw [e1, e2]; simp only [Phi]; rw [p1, p2]
      rcases v with ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩
      · have := B (by omega); have := A' v1; omega
      · have := B v2; have := C' v1 (by omega); omega
      · have := C v2; have := B' v1 (by omega); omega
    · have q2 : a = k := by omega
      subst q2
      have e1 : ext (2*m+1) a true = true := by simp [ext, q]
      have e2 : nxt (2*m+1) true a true a = (a+1, false, a+1) := by
        simp [nxt, show ¬ a = 2*m by omega]
      rw [e1, e2]; simp only [Phi]
      rcases v with ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩ | ⟨v1, v2, v3⟩
      · have p1 : pos (2*m+1) a true = 2*m+1-a := by simp only [pos]; split <;> omega
        have p2 : pos (2*m+1) (a+1) false = 2*m+1-(a+1) := by simp only [pos]; split <;> omega
        rw [p1, p2]; have := B (by omega); have := A2 v1; omega
      · have p1 : pos (2*m+1) a true = 2*m+1-a := by simp only [pos]; split <;> omega
        have p2 : pos (2*m+1) (a+1) false = 2*m+1-(a+1) := by simp only [pos]; split <;> omega
        rw [p1, p2]; have := B v2; have := C2 v1 (by omega); omega
      · have p1 : pos (2*m+1) a true = 2*(2*m+1)-a := by simp only [pos]; split <;> omega
        have p2 : pos (2*m+1) (a+1) false = 2*(2*m+1)-(a+1) := by simp only [pos]; split <;> omega
        rw [p1, p2]; have := C v2; have := B2 v1 (by omega); omega

end ResetOdd
