/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Nonsemilinear return sets from Theorem 4.9 -/

@[expose] public section
namespace EffectiveDML

/-- A strictly growing sequence with arbitrarily large gaps beyond every
threshold has non-semilinear graph, by projection onto the second coordinate. -/
theorem graph_not_semilinear_of_gaps (f : ℕ → ℕ) (hmono : StrictMono f)
    (hgaps : ∀ K p : ℕ, 0 < p → ∃ n, K ≤ f n ∧ f n + p < f (n+1)) :
    ¬ IsSemilinearSet {x : ℕ × ℕ | x.2 = f x.1} := by
  intro h
  have him := h.image (AddMonoidHom.snd ℕ ℕ)
  have he : (AddMonoidHom.snd ℕ ℕ) '' {x : ℕ × ℕ | x.2 = f x.1} = Set.range f := by
    ext y
    constructor
    · rintro ⟨⟨n,x⟩, hx, rfl⟩
      exact ⟨n,hx.symm⟩
    · rintro ⟨n,rfl⟩
      exact ⟨(n,f n),rfl,rfl⟩
  rw [he, Nat.isSemilinearSet_iff_ultimately_periodic] at him
  obtain ⟨K,p,hp,hper⟩ := him
  obtain ⟨n,hK,hgap⟩ := hgaps K p hp
  obtain ⟨m,hm⟩ := (hper (f n) hK).mp (Set.mem_range_self n)
  by_cases hmn : m ≤ n
  · have := hmono.monotone hmn
    omega
  · have := hmono.monotone (show n+1 ≤ m by omega)
    omega

theorem square_graph_not_semilinear :
    ¬ IsSemilinearSet {x : ℕ × ℕ | x.2 = x.1 ^ 2} := by
  apply graph_not_semilinear_of_gaps (fun n => n ^ 2)
  · intro x y h
    exact Nat.pow_lt_pow_left h (by decide)
  · intro K p hp
    let n := K+p+1
    have hex : (n+1)^2 = n^2 + (2*n+1) := by ring
    refine ⟨n, ?_, ?_⟩
    · dsimp [n]; nlinarith
    · rw [hex]
      exact Nat.add_lt_add_left (by dsimp [n]; omega) _

theorem two_pow_graph_not_semilinear :
    ¬ IsSemilinearSet {x : ℕ × ℕ | x.2 = 2 ^ x.1} := by
  apply graph_not_semilinear_of_gaps (fun n => 2 ^ n)
  · exact pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))
  · intro K p hp
    have h : K+p < 2^(K+p) := Nat.lt_two_pow_self
    refine ⟨K+p, by omega, ?_⟩
    rw [pow_succ]; omega

/-- The two points of a split two-dimensional torus and its two commuting maps
are represented in the group of rational units. -/
def torusSquareFirst (z : ℚˣ × ℚˣ) : ℚˣ × ℚˣ := (z.1 ^ 2, z.2)

def torusDoubleSecond (z : ℚˣ × ℚˣ) : ℚˣ × ℚˣ :=
  (z.1, Units.mk0 (2 : ℚ) (by decide) * z.2)

private def twoUnit : ℚˣ := Units.mk0 2 (by decide)

private theorem iter_square (z : ℚˣ × ℚˣ) (n : ℕ) :
    torusSquareFirst^[n] z = (z.1 ^ (2 ^ n), z.2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    change ((z.1 ^ 2) ^ (2 ^ n), z.2) = _
    rw [← pow_mul, pow_succ' 2 n]

private theorem iter_double (z : ℚˣ × ℚˣ) (n : ℕ) :
    torusDoubleSecond^[n] z = (z.1, twoUnit ^ n * z.2) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => simp [Function.iterate_succ_apply, ih, torusDoubleSecond, twoUnit, pow_succ, mul_assoc]

/-- Theorem 4.9(2). Starting at (2,1), the two maps hit the diagonal exactly
at the pairs (n,2^n), and the set of such pairs is not semilinear. -/
theorem torus_diagonal_returns :
    Function.Commute torusSquareFirst torusDoubleSecond ∧
      let z₀ : ℚˣ × ℚˣ := (Units.mk0 2 (by decide), 1)
      let R := {p : ℕ × ℕ | let z := torusSquareFirst^[p.1] (torusDoubleSecond^[p.2] z₀)
                            z.1 = z.2}
      R = {p : ℕ × ℕ | p.2 = 2 ^ p.1} ∧ ¬ IsSemilinearSet R := by
  refine ⟨fun _ => rfl, ?_⟩
  suffices he : {p : ℕ × ℕ | let z := torusSquareFirst^[p.1] (torusDoubleSecond^[p.2] (twoUnit,1))
                            z.1 = z.2} = {p : ℕ × ℕ | p.2 = 2 ^ p.1} from
    ⟨he, he ▸ two_pow_graph_not_semilinear⟩
  ext p
  change (torusSquareFirst^[p.1] (torusDoubleSecond^[p.2] (twoUnit,1))).1 =
    (torusSquareFirst^[p.1] (torusDoubleSecond^[p.2] (twoUnit,1))).2 ↔ _
  rw [iter_square, iter_double]
  simp only [mul_one]
  constructor
  · intro h
    have h' := congrArg (fun x : ℚˣ => (x : ℚ)) h
    change (2 : ℚ) ^ (2 ^ p.1) = 2 ^ p.2 at h'
    exact ((pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective h').symm
  · intro h
    change p.2 = 2 ^ p.1 at h
    rw [h]

end EffectiveDML
