/- Circular distance on 2n places, and the potential.  No automata here. -/
namespace Fam

/-- circular distance modulo 2n of two numbers in 0..2n-1 -/
def cd (n s t : Nat) : Nat := min (max s t - min s t) (2*n - (max s t - min s t))
def up (n u : Nat) : Nat := if u + 1 = 2*n then 0 else u + 1
def dn (n u : Nat) : Nat := if u = 0 then 2*n - 1 else u - 1

/-- the potential with centre values p.1 (places 0, 2j+1) and p.2 (places 1, 2j) -/
def Fv (n j : Nat) (p : Nat × Nat) (u : Nat) : Nat :=
  min (min (p.1 + cd n u 0) (p.2 + cd n u 1)) (min (p.1 + cd n u (2*j+1)) (p.2 + cd n u (2*j)))

theorem cd_self (n s : Nat) : cd n s s = 0 := by unfold cd; omega
theorem cd_up {n u c : Nat} (hu : u < 2*n) (hc : c < 2*n) (hn : 4 ≤ n) :
    cd n u c ≤ cd n (up n u) c + 1 := by unfold cd up; split <;> omega
theorem cd_dn {n u c : Nat} (hu : u < 2*n) (hc : c < 2*n) (hn : 4 ≤ n) :
    cd n u c ≤ cd n (dn n u) c + 1 := by unfold cd dn; split <;> omega
theorem cd_desc {n u c : Nat} (hu : u < 2*n) (hc : c < 2*n) (hn : 4 ≤ n) (h : cd n u c ≠ 0) :
    cd n (up n u) c + 1 ≤ cd n u c ∨ cd n (dn n u) c + 1 ≤ cd n u c := by
  unfold cd up dn at *; split <;> split <;> omega

theorem Fv_up {n j u : Nat} (p : Nat × Nat) (hu : u < 2*n) (hj : j < n) (hn : 4 ≤ n) :
    Fv n j p u ≤ Fv n j p (up n u) + 1 := by
  have a := cd_up (c := 0) hu (by omega) hn
  have b := cd_up (c := 1) hu (by omega) hn
  have c := cd_up (c := 2*j+1) hu (by omega) hn
  have d := cd_up (c := 2*j) hu (by omega) hn
  unfold Fv; omega
theorem Fv_dn {n j u : Nat} (p : Nat × Nat) (hu : u < 2*n) (hj : j < n) (hn : 4 ≤ n) :
    Fv n j p u ≤ Fv n j p (dn n u) + 1 := by
  have a := cd_dn (c := 0) hu (by omega) hn
  have b := cd_dn (c := 1) hu (by omega) hn
  have c := cd_dn (c := 2*j+1) hu (by omega) hn
  have d := cd_dn (c := 2*j) hu (by omega) hn
  unfold Fv; omega

theorem min_desc {p q p1 q1 p2 q2 : Nat} (ha : p1 + 1 ≤ p ∨ p2 + 1 ≤ p)
    (hb : q1 + 1 ≤ q ∨ q2 + 1 ≤ q) :
    min p1 q1 + 1 ≤ min p q ∨ min p2 q2 + 1 ≤ min p q := by omega

/-- away from the four centres some step lowers the potential -/
theorem Fv_desc {n j u : Nat} (p : Nat × Nat) (hu : u < 2*n) (hj : j < n) (hn : 4 ≤ n)
    (h0 : u ≠ 0) (h1 : u ≠ 1) (h2 : u ≠ 2*j) (h3 : u ≠ 2*j+1) :
    Fv n j p (up n u) + 1 ≤ Fv n j p u ∨ Fv n j p (dn n u) + 1 ≤ Fv n j p u := by
  have ne : ∀ c, c < 2*n → u ≠ c → cd n u c ≠ 0 := by
    intro c hc h; unfold cd; omega
  have a : ∀ x c, c < 2*n → u ≠ c → x + cd n (up n u) c + 1 ≤ x + cd n u c ∨
      x + cd n (dn n u) c + 1 ≤ x + cd n u c := by
    intro x c hc h
    rcases cd_desc hu hc hn (ne c hc h) with q | q
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  exact min_desc (min_desc (a p.1 0 (by omega) h0) (a p.2 1 (by omega) h1))
    (min_desc (a p.1 (2*j+1) (by omega) h3) (a p.2 (2*j) (by omega) h2))

/-- values at the four centres -/
theorem Fv_ends {n j : Nat} (p : Nat × Nat) (hj : j < n) (hj1 : 1 ≤ j) (hn : 4 ≤ n)
    (h1 : p.1 ≤ p.2 + 1) (h2 : p.2 ≤ p.1 + 1) :
    Fv n j p 0 = p.1 ∧ Fv n j p 1 = p.2 ∧ Fv n j p (2*j+1) = p.1 ∧ Fv n j p (2*j) = p.2 := by
  have e : ∀ s t, s < 2*n → t < 2*n → s ≠ t → 1 ≤ cd n s t := by
    intro s t hs ht h; unfold cd; omega
  have z := cd_self n
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Fv
  · have := z 0; have := e 0 1 (by omega) (by omega) (by omega)
    have := e 0 (2*j) (by omega) (by omega) (by omega); omega
  · have := z 1; have := e 1 0 (by omega) (by omega) (by omega)
    have := e 1 (2*j+1) (by omega) (by omega) (by omega); omega
  · have := z (2*j+1); have := e (2*j+1) (2*j) (by omega) (by omega) (by omega)
    have := e (2*j+1) 1 (by omega) (by omega) (by omega); omega
  · have := z (2*j); have := e (2*j) (2*j+1) (by omega) (by omega) (by omega)
    have := e (2*j) 0 (by omega) (by omega) (by omega); omega

theorem Fv_ge {n j u : Nat} (p : Nat × Nat) : min p.1 p.2 ≤ Fv n j p u := by unfold Fv; omega

/-- the two kinds of extension lead to equal potentials (reflection symmetry) -/
theorem Fv_sym {n m j j' : Nat} (p : Nat × Nat) (hn : 4 ≤ n) (hj : 1 ≤ j) (hjn : j < n)
    (hm : 1 ≤ m) (hmn : 2*m+1 ≤ n) (h : j' = j + m ∨ j' + n = j + m) :
    Fv n j' p (2*j) = Fv n j' p (2*m+1) ∧ Fv n j' p (2*j-1) = Fv n j' p (2*m+2) := by
  have e1 : cd n (2*j) 0 = cd n (2*m+1) (2*j'+1) := by unfold cd; omega
  have e2 : cd n (2*j) 1 = cd n (2*m+1) (2*j') := by unfold cd; omega
  have e3 : cd n (2*j) (2*j'+1) = cd n (2*m+1) 0 := by unfold cd; omega
  have e4 : cd n (2*j) (2*j') = cd n (2*m+1) 1 := by unfold cd; omega
  have f1 : cd n (2*j-1) 0 = cd n (2*m+2) (2*j'+1) := by unfold cd; omega
  have f2 : cd n (2*j-1) 1 = cd n (2*m+2) (2*j') := by unfold cd; omega
  have f3 : cd n (2*j-1) (2*j'+1) = cd n (2*m+2) 0 := by unfold cd; omega
  have f4 : cd n (2*j-1) (2*j') = cd n (2*m+2) 1 := by unfold cd; omega
  unfold Fv
  rw [e1, e2, e3, e4, f1, f2, f3, f4]
  constructor <;> omega

end Fam
