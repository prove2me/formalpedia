-- Prove2me | Definitions.hex_b0.hex_af.Def_MetricVoting_Transport_TwoPoint
-- name    : MetricVoting_Transport_TwoPoint
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T05:29:28.593389+00:00
-- url     : https://prove2.me/theorems/b0af63d6-b999-5afa-8cbf-051b982e9c1d
-- title:
--   Exact transport on a two-point space
-- statement:
--   The two-point formula is stated for `Bool`; `false` and `true` are the two
--   candidate labels.

import Definitions.hex_73.hex_4e.Def_MetricVoting_Transport_Bounds

/-!
# Exact transport on a two-point space

The two-point formula is stated for `Bool`; `false` and `true` are the two
candidate labels.
-/

set_option autoImplicit false

namespace MetricVoting.Transport

open scoped BigOperators ENNReal Classical

noncomputable section

theorem bool_sum_probabilityMass (p : PMF Bool) :
    probabilityMass p true + probabilityMass p false = 1 := by
  simpa only [Fintype.sum_bool] using sum_probabilityMass_eq_one p

/-- Joint weights used when the mass of `true` increases from `p` to `q`. -/
def boolMoveUpWeight (p q : PMF Bool) (z : Bool × Bool) : ENNReal :=
  if z = (true, true) then p true
  else if z = (false, true) then
    ENNReal.ofReal (probabilityMass q true - probabilityMass p true)
  else if z = (false, false) then q false
  else 0

theorem boolMoveUpWeight_sum_eq_one (p q : PMF Bool)
    (h : p true ≤ q true) :
    ∑ z : Bool × Bool, boolMoveUpWeight p q z = 1 := by
  have hR : probabilityMass p true ≤ probabilityMass q true := by
    exact ENNReal.toReal_mono (q.apply_ne_top true) h
  have hdelta : 0 ≤ probabilityMass q true - probabilityMass p true := sub_nonneg.mpr hR
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp only [boolMoveUpWeight, Bool.false_eq_true, Prod.mk.injEq, and_false,
    ↓reduceIte, and_true, Bool.true_eq_false]
  have hfinite :
      p true + (ENNReal.ofReal
        (probabilityMass q true - probabilityMass p true) + q false) ≠ ⊤ := by
    exact ENNReal.add_ne_top.2 ⟨p.apply_ne_top true,
      ENNReal.add_ne_top.2 ⟨by simp, q.apply_ne_top false⟩⟩
  have hinner :
      ENNReal.ofReal (probabilityMass q true - probabilityMass p true) + q false ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨by simp, q.apply_ne_top false⟩
  simp only [add_zero]
  apply (ENNReal.toReal_eq_toReal_iff' hfinite ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_add (p.apply_ne_top true) hinner]
  rw [ENNReal.toReal_add (by simp) (q.apply_ne_top false)]
  rw [ENNReal.toReal_ofReal hdelta]
  simp only [ENNReal.toReal_one]
  change probabilityMass p true +
      (probabilityMass q true - probabilityMass p true + probabilityMass q false) = 1
  linarith [bool_sum_probabilityMass q]

theorem boolMoveUp_false_marginal (p q : PMF Bool)
    (h : p true ≤ q true) :
    ENNReal.ofReal (probabilityMass q true - probabilityMass p true) + q false =
      p false := by
  have hR : probabilityMass p true ≤ probabilityMass q true :=
    ENNReal.toReal_mono (q.apply_ne_top true) h
  have hdelta : 0 ≤ probabilityMass q true - probabilityMass p true := sub_nonneg.mpr hR
  have hleft :
      ENNReal.ofReal (probabilityMass q true - probabilityMass p true) + q false ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨by simp, q.apply_ne_top false⟩
  apply (ENNReal.toReal_eq_toReal_iff' hleft (p.apply_ne_top false)).mp
  rw [ENNReal.toReal_add (by simp) (q.apply_ne_top false),
    ENNReal.toReal_ofReal hdelta]
  change probabilityMass q true - probabilityMass p true + probabilityMass q false =
    probabilityMass p false
  linarith [bool_sum_probabilityMass p, bool_sum_probabilityMass q]

theorem boolMoveUp_true_marginal (p q : PMF Bool)
    (h : p true ≤ q true) :
    p true + ENNReal.ofReal
      (probabilityMass q true - probabilityMass p true) = q true := by
  have hR : probabilityMass p true ≤ probabilityMass q true :=
    ENNReal.toReal_mono (q.apply_ne_top true) h
  have hdelta : 0 ≤ probabilityMass q true - probabilityMass p true := sub_nonneg.mpr hR
  have hleft :
      p true + ENNReal.ofReal
        (probabilityMass q true - probabilityMass p true) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨p.apply_ne_top true, by simp⟩
  apply (ENNReal.toReal_eq_toReal_iff' hleft (q.apply_ne_top true)).mp
  rw [ENNReal.toReal_add (p.apply_ne_top true) (by simp),
    ENNReal.toReal_ofReal hdelta]
  change probabilityMass p true +
    (probabilityMass q true - probabilityMass p true) = probabilityMass q true
  linarith

/-- The explicit upper coupling when `p true ≤ q true`. -/
def boolMoveUpCoupling (p q : PMF Bool) (h : p true ≤ q true) : Coupling p q where
  joint := PMF.ofFintype (boolMoveUpWeight p q) (boolMoveUpWeight_sum_eq_one p q h)
  fst_marginal a := by
    cases a <;>
      simp only [PMF.ofFintype_apply, Fintype.sum_bool, boolMoveUpWeight,
        Bool.false_eq_true, Prod.mk.injEq, and_false, ↓reduceIte, and_true,
        Bool.true_eq_false, false_and, add_zero]
    · exact boolMoveUp_false_marginal p q h
  snd_marginal b := by
    cases b <;>
      simp only [PMF.ofFintype_apply, Fintype.sum_bool, boolMoveUpWeight,
        Bool.false_eq_true, Prod.mk.injEq, and_false, ↓reduceIte, and_true,
        Bool.true_eq_false, zero_add]
    exact boolMoveUp_true_marginal p q h

section Formula

variable [PseudoMetricSpace Bool]

theorem transportCost_boolMoveUp (p q : PMF Bool) (h : p true ≤ q true) :
    transportCost dist (boolMoveUpCoupling p q h) =
      (probabilityMass q true - probabilityMass p true) * dist false true := by
  have hR : probabilityMass p true ≤ probabilityMass q true :=
    ENNReal.toReal_mono (q.apply_ne_top true) h
  have hdelta : 0 ≤ probabilityMass q true - probabilityMass p true := sub_nonneg.mpr hR
  simp [transportCost, probabilityMass, boolMoveUpCoupling, boolMoveUpWeight, dist_comm]
  exact Or.inl hR

omit [PseudoMetricSpace Bool] in
theorem bool_coupling_fst_true {p q : PMF Bool} (c : Coupling p q) :
    probabilityMass c.joint (true, true) + probabilityMass c.joint (true, false) =
      probabilityMass p true := by
  have h := congrArg ENNReal.toReal (c.fst_marginal true)
  rw [Fintype.sum_bool] at h
  rw [ENNReal.toReal_add (c.joint.apply_ne_top (true, true))
    (c.joint.apply_ne_top (true, false))] at h
  exact h

omit [PseudoMetricSpace Bool] in
theorem bool_coupling_snd_true {p q : PMF Bool} (c : Coupling p q) :
    probabilityMass c.joint (true, true) + probabilityMass c.joint (false, true) =
      probabilityMass q true := by
  have h := congrArg ENNReal.toReal (c.snd_marginal true)
  rw [Fintype.sum_bool] at h
  rw [ENNReal.toReal_add (c.joint.apply_ne_top (true, true))
    (c.joint.apply_ne_top (false, true))] at h
  exact h

theorem transportCost_bool (p q : PMF Bool) (c : Coupling p q) :
    transportCost dist c =
      (probabilityMass c.joint (true, false) +
        probabilityMass c.joint (false, true)) * dist false true := by
  simp [transportCost, dist_comm]
  ring

theorem bool_coupling_cost_lower (p q : PMF Bool) (c : Coupling p q) :
    |probabilityMass p true - probabilityMass q true| * dist false true ≤
      transportCost dist c := by
  let x := probabilityMass c.joint (true, false)
  let y := probabilityMass c.joint (false, true)
  have hx : 0 ≤ x := probabilityMass_nonneg _ _
  have hy : 0 ≤ y := probabilityMass_nonneg _ _
  have hdiff : probabilityMass p true - probabilityMass q true = x - y := by
    dsimp only [x, y]
    linarith [bool_coupling_fst_true c, bool_coupling_snd_true c]
  have habs : |x - y| ≤ x + y := by
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [hdiff, transportCost_bool p q c]
  exact mul_le_mul_of_nonneg_right habs dist_nonneg

theorem bool_emd_lower (p q : PMF Bool) :
    |probabilityMass p true - probabilityMass q true| * dist false true ≤
      emd p q := by
  apply le_csInf (feasibleCosts_nonempty p q)
  rintro x ⟨c, rfl⟩
  exact bool_coupling_cost_lower p q c

/-- Exact EMD formula for arbitrary lotteries on two points. -/
theorem emd_bool (p q : PMF Bool) :
    emd p q =
      |probabilityMass p true - probabilityMass q true| * dist false true := by
  apply le_antisymm
  · rcases le_total (p true) (q true) with hpq | hqp
    · have hpqR : probabilityMass p true ≤ probabilityMass q true :=
        ENNReal.toReal_mono (q.apply_ne_top true) hpq
      calc
        emd p q ≤ transportCost dist (boolMoveUpCoupling p q hpq) :=
          emd_le_transportCost p q _
        _ = (probabilityMass q true - probabilityMass p true) * dist false true :=
          transportCost_boolMoveUp p q hpq
        _ = |probabilityMass p true - probabilityMass q true| * dist false true := by
          rw [abs_of_nonpos (sub_nonpos.mpr hpqR)]
          ring
    · have hqpR : probabilityMass q true ≤ probabilityMass p true :=
        ENNReal.toReal_mono (p.apply_ne_top true) hqp
      calc
        emd p q = emd q p := emd_symm p q
        _ ≤ transportCost dist (boolMoveUpCoupling q p hqp) :=
          emd_le_transportCost q p _
        _ = (probabilityMass p true - probabilityMass q true) * dist false true :=
          transportCost_boolMoveUp q p hqp
        _ = |probabilityMass p true - probabilityMass q true| * dist false true := by
          rw [abs_of_nonneg (sub_nonneg.mpr hqpR)]
  · exact bool_emd_lower p q

end Formula

end

end MetricVoting.Transport


