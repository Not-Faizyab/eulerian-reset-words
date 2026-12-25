/-
The explicit shortest reset word of Theorem 1: w_m = (d²(cd)^m)^(m-1) d²(cd)^(m-1) for n = 2m+1 states.
In words, `false` is the letter c and `true` is the letter d.  The proof follows Section 4 of the paper.
-/
import FamI
namespace Fam

/-- the word `w` repeated `k` times -/
def rep : Nat → List Bool → List Bool
  | 0, _ => []
  | k+1, w => w ++ rep k w

/-- the word w_m of Theorem 1 -/
def word (m : Nat) : List Bool :=
  rep (m-1) ([true, true] ++ rep m [false, true]) ++ ([true, true] ++ rep (m-1) [false, true])

theorem rep_add (a b : Nat) (w : List Bool) : rep (a+b) w = rep a w ++ rep b w := by
  induction a with
  | zero => simp [rep]
  | succ a ih => rw [show a+1+b = (a+b)+1 by omega]; simp only [rep]; rw [ih, List.append_assoc]

theorem rep_length (k : Nat) (w : List Bool) : (rep k w).length = k * w.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => simp only [rep, List.length_append]; rw [ih, Nat.succ_mul]; omega

/-- the word d² -/
theorem run_dd {m y : Nat} (hm : 2 ≤ m) (hy : y ≤ 2*m) :
    run (2*m+1) 2 [true, true] y = if y = 0 then 1 else if y = 2*m then 2*m-1 else y := by
  have h1 := step_lt (n := 2*m+1) (g := 2) (by omega) (by omega) (by omega) true (y := y) (by omega)
  simp only [run, step] at h1 ⊢
  rw [stepD_eq (by omega) (by omega) (by omega) h1, stepD_eq (by omega) (by omega) (by omega) (by omega)]
  (repeat' split) <;> omega

/-- the word cd -/
theorem run_cd {m y : Nat} (hm : 2 ≤ m) (hy : y ≤ 2*m) :
    run (2*m+1) 2 [false, true] y = if y ≤ 1 then 2*m else if y = 2 then 1 else y-2 := by
  have h1 := step_lt (n := 2*m+1) (g := 2) (by omega) (by omega) (by omega) false (y := y) (by omega)
  simp only [run, step] at h1 ⊢
  rw [stepD_eq (by omega) (by omega) (by omega) h1, stepC_eq (by omega) (by omega)]
  (repeat' split) <;> omega

/-- a state y ≥ 1 reaches the state 1 after ⌊y/2⌋ repetitions of cd -/
theorem down_to_one {m : Nat} (hm : 2 ≤ m) : ∀ (j y : Nat), 1 ≤ y → y ≤ 2*m → y/2 = j →
    run (2*m+1) 2 (rep j [false, true]) y = 1
  | 0, y, h1, _, h => by simp only [rep, run]; omega
  | j+1, y, h1, h2, h => by
    simp only [rep]; rw [run_append, run_cd hm h2]
    have a : ¬ y ≤ 1 := by omega
    rw [if_neg a]
    by_cases b : y = 2
    · rw [if_pos b]; exact down_to_one hm j 1 (by omega) (by omega) (by omega)
    · rw [if_neg b]; exact down_to_one hm j (y-2) (by omega) (by omega) (by omega)

/-- as long as the state stays at least 2, every repetition of cd subtracts 2 -/
theorem down {m : Nat} (hm : 2 ≤ m) : ∀ (k y : Nat), 2*k+2 ≤ y → y ≤ 2*m →
    run (2*m+1) 2 (rep k [false, true]) y = y - 2*k
  | 0, y, _, _ => by simp only [rep, run]; omega
  | k+1, y, h1, h2 => by
    simp only [rep]; rw [run_append, run_cd hm h2, if_neg (by omega), if_neg (by omega),
      down hm k (y-2) (by omega) (by omega)]; omega

/-- (cd)^m takes y to 2⌊y/2⌋+2 for 1 ≤ y ≤ 2m-1 -/
theorem run_cd_m {m y : Nat} (hm : 2 ≤ m) (h1 : 1 ≤ y) (h2 : y ≤ 2*m-1) :
    run (2*m+1) 2 (rep m [false, true]) y = 2*(y/2)+2 := by
  have e : m = y/2 + (1 + (m-y/2-1)) := by omega
  have r : rep m [false, true] = rep (y/2) [false, true] ++ ([false, true] ++ rep (m-y/2-1) [false, true]) := by
    conv => lhs; rw [e]
    rw [rep_add, rep_add]; simp [rep]
  rw [r, run_append, down_to_one hm (y/2) y h1 (by omega) rfl, run_append, run_cd hm (by omega), if_pos (by omega),
    down hm (m-y/2-1) (2*m) (by omega) (by omega)]
  omega

/-- d²(cd)^m takes every state y to min(2⌊y/2⌋+2, 2m) -/
theorem run_block {m y : Nat} (hm : 2 ≤ m) (hy : y ≤ 2*m) :
    run (2*m+1) 2 ([true, true] ++ rep m [false, true]) y = min (2*(y/2)+2) (2*m) := by
  rw [run_append, run_dd hm hy]
  by_cases a : y = 0
  · rw [if_pos a, run_cd_m hm (by omega) (by omega)]; omega
  · rw [if_neg a]
    by_cases b : y = 2*m
    · rw [if_pos b, run_cd_m hm (by omega) (by omega)]; omega
    · rw [if_neg b, run_cd_m hm (by omega) (by omega)]; omega

/-- after i+1 repetitions of the block: min(2⌊y/2⌋+2(i+1), 2m) -/
theorem run_blocks {m : Nat} (hm : 2 ≤ m) : ∀ (i y : Nat), y ≤ 2*m →
    run (2*m+1) 2 (rep (i+1) ([true, true] ++ rep m [false, true])) y = min (2*(y/2)+2*(i+1)) (2*m)
  | 0, y, h => by
    have : rep (0+1) ([true, true] ++ rep m [false, true]) = [true, true] ++ rep m [false, true] := by simp [rep]
    rw [this, run_block hm h]
  | i+1, y, h => by
    have : rep (i+1+1) ([true, true] ++ rep m [false, true])
        = ([true, true] ++ rep m [false, true]) ++ rep (i+1) ([true, true] ++ rep m [false, true]) := rfl
    rw [this, run_append, run_block hm h, run_blocks hm i _ (by omega)]; omega

/-- the word w_m takes every state to 1 -/
theorem run_word {m y : Nat} (hm : 2 ≤ m) (hy : y ≤ 2*m) : run (2*m+1) 2 (word m) y = 1 := by
  unfold word
  obtain ⟨i, hi⟩ : ∃ i, m-1 = i+1 := ⟨m-2, by omega⟩
  rw [run_append]
  have h := run_blocks hm i y hy
  rw [hi, h, run_append, run_dd hm (by omega)]
  by_cases a : min (2*(y/2)+2*(i+1)) (2*m) = 2*m
  · rw [if_neg (by omega), if_pos a]; exact down_to_one hm (i+1) _ (by omega) (by omega) (by omega)
  · rw [if_neg (by omega), if_neg a]; exact down_to_one hm (i+1) _ (by omega) (by omega) (by omega)

theorem word_length {m : Nat} (hm : 2 ≤ m) : (word m).length = ((2*m+1)*(2*m+1) - 5) / 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, m = s+2 := ⟨m-2, by omega⟩
  unfold word
  simp only [List.length_append, rep_length, List.length_cons, List.length_nil]
  have a : (s+2-1) * (0+1+1 + (s+2)*(0+1+1)) + (0+1+1 + (s+2-1)*(0+1+1)) = 2*(s*s) + 10*s + 10 := by
    rw [show s+2-1 = s+1 by omega]; grind
  have b : (2*(s+2)+1)*(2*(s+2)+1) = 4*(s*s) + 20*s + 25 := by grind
  rw [a, b]; omega

/-- Theorem 1 of the paper.  For n = 2m+1 ≥ 5 the automaton M_n = B(n,2) is Eulerian, its reset threshold is
(n²-5)/2, and the word w_m is a reset word of this length. -/
theorem theorem_one (hm : 2 ≤ m) :
    Exact (2*m+1) 2 (((2*m+1)*(2*m+1) - 5) / 2) ∧
    Resets (2*m+1) 2 (word m) ∧ (word m).length = ((2*m+1)*(2*m+1) - 5) / 2 :=
  ⟨main_odd hm, ⟨1, fun _ hy => run_word hm (by omega)⟩, word_length hm⟩

end Fam

-- the word for n = 5 is ddcdcd ddcd
#eval (Fam.word 2).map (fun b => if b then 'd' else 'c')
#print axioms Fam.theorem_one
