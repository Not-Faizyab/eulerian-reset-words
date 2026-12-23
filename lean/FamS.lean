import FamD
/- Finite sums, and summing over the residues m*k mod n in scrambled order. -/
namespace Fam

def S (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N+1 => S f N + f N

theorem S_congr {f h : Nat → Nat} : ∀ {N : Nat}, (∀ i, i < N → f i = h i) → S f N = S h N
  | 0, _ => rfl
  | N+1, H => by simp only [S]; rw [S_congr (fun i hi => H i (by omega)), H N (by omega)]
theorem S_zero : ∀ N, S (fun _ => 0) N = 0
  | 0 => rfl
  | N+1 => by simp only [S, S_zero N]
theorem S_add (f h : Nat → Nat) : ∀ N, S (fun i => f i + h i) N = S f N + S h N
  | 0 => rfl
  | N+1 => by simp only [S, S_add f h N]; omega
theorem S_comm (f : Nat → Nat → Nat) (K : Nat) : ∀ N,
    S (fun i => S (fun j => f i j) K) N = S (fun j => S (fun i => f i j) N) K
  | 0 => (S_zero K).symm
  | N+1 => by simp only [S, S_comm f K N, S_add]
theorem S_point (f : Nat → Nat) (c : Nat) : ∀ N,
    S (fun v => if v = c then f v else 0) N = if c < N then f c else 0
  | 0 => by simp [S]
  | N+1 => by
    simp only [S, S_point f c N]
    by_cases h1 : N = c
    · subst h1; simp
    · by_cases h2 : c < N
      · simp [h1, h2, show c < N + 1 by omega]
      · simp [h1, h2, show ¬ c < N + 1 by omega]
theorem S_le {f h : Nat → Nat} : ∀ {N : Nat}, (∀ i, i < N → f i ≤ h i) → S f N ≤ S h N
  | 0, _ => Nat.le_refl 0
  | N+1, H => Nat.add_le_add (S_le fun i hi => H i (by omega)) (H N (by omega))
/-- termwise ≤ and equal sums force termwise equality -/
theorem S_eq {f h : Nat → Nat} : ∀ {N : Nat}, (∀ i, i < N → f i ≤ h i) → S f N = S h N →
    ∀ i, i < N → f i = h i
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | N+1, H, E, i, hi => by
    have a := S_le (f := f) (h := h) (N := N) fun i hi => H i (by omega)
    have b := H N (by omega)
    simp only [S] at E
    rcases Nat.lt_or_ge i N with q | q
    · exact S_eq (fun i hi => H i (by omega)) (by omega) i q
    · obtain rfl : i = N := by omega
      omega

variable {m n g : Nat}

/-- every residue is some m*k -/
theorem M_surj (hn : 4 ≤ n) (hg : (g*m+1) % n = 0) {v : Nat} (hv : v < n) : ∃ k, k < n ∧ M m n k = v := by
  have hb : (g*v) % n < n := Nat.mod_lt _ (by omega)
  -- M(gv) + v ≡ 0
  have h1 : (M m n ((g*v) % n) + v) % n = 0 := by
    unfold M
    rw [Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod,
      show m * (g*v) + v = (g*m+1) * v by rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm m g],
      Nat.mul_mod, hg, Nat.zero_mul, Nat.zero_mod]
  generalize (g*v) % n = b at hb h1
  have hMb := M_lt (m := m) (a := b) hn
  have two : ∀ s, s < 2*n → s % n = 0 → s = 0 ∨ s = n := by
    intro s hs h; rcases mod_cases' hs with q | q <;> omega
  refine ⟨if b = 0 then 0 else n - b, by split <;> omega, ?_⟩
  split
  · rename_i h; subst h; rw [M_zero] at h1 ⊢
    rcases two _ (by omega) h1 with q | q <;> omega
  · rename_i h
    have h2 : (M m n (n-b) + M m n b) % n = 0 := by
      unfold M; rw [← Nat.add_mod, ← Nat.mul_add, show n - b + b = n by omega, Nat.mul_mod_left]
    have hMk := M_lt (m := m) (a := n-b) hn
    have p := M_pos hn hg hb h
    have q := M_pos hn hg (a := n-b) (by omega) (by omega)
    rcases two _ (by omega) h1 with s | s <;> rcases two _ (by omega) h2 with t | t <;> omega
where
  mod_cases' {x n : Nat} (h : x < 2*n) : (x < n ∧ x % n = x) ∨ (n ≤ x ∧ x % n = x - n) := by
    rcases Nat.lt_or_ge x n with h1 | h1
    · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
    · exact Or.inr ⟨h1, by rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]⟩

/-- the scrambled order does not change a sum over all residues -/
theorem S_scramble (hn : 4 ≤ n) (hg : (g*m+1) % n = 0) (f : Nat → Nat) :
    S (fun k => f (M m n k)) n = S f n := by
  have a : S (fun k => f (M m n k)) n =
      S (fun k => S (fun v => if v = M m n k then f v else 0) n) n :=
    S_congr fun k _ => by rw [S_point, if_pos (M_lt hn)]
  rw [a, S_comm (fun k v => if v = M m n k then f v else 0)]
  refine S_congr fun v hv => ?_
  obtain ⟨k, hk, hkv⟩ := M_surj hn hg hv
  have b : S (fun i => if v = M m n i then f v else 0) n = S (fun i => if i = k then f v else 0) n :=
    S_congr fun i hi => by
      by_cases h : i = k
      · subst h; rw [if_pos hkv.symm, if_pos rfl]
      · rw [if_neg h, if_neg (fun q => h (M_inj hn hg hi hk (q.symm.trans hkv.symm)))]
  rw [b, S_point (fun _ => f v), if_pos hk]

end Fam
