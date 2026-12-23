import FamA
namespace Fam

theorem mem_nxt_d2 {n g a k y : Nat} (hn : 4 ≤ n) (hg : 1 ≤ g) (hgn : g < n) (ha : a < n)
    (hk : 1 ≤ k) (hkn : k < n) (hy : y < n) :
    Mem n a false k (step n g true y) ↔
      Mem n (nxt n g true a false k).1 (nxt n g true a false k).2.1 (nxt n g true a false k).2.2 y := by
  simp only [step]; rw [stepD_eq hn hg hgn hy]
  simp only [nxt, wrap]
  (repeat' split) <;> simp only [Mem] <;> (repeat' split) <;> omega

end Fam
