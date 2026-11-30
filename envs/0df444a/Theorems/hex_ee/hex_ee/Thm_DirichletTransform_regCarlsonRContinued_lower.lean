-- Prove2me | Theorems.hex_ee.hex_ee.Thm_DirichletTransform_regCarlsonRContinued_lower
-- name    : DirichletTransform.regCarlsonRContinued_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:44:36.834922+00:00
-- url     : https://prove2.me/theorems/eeee66ef-7bf3-5d37-8559-df4eedf17a92
-- title:
--   Dirichlet Transform: reg Carlson RContinued lower
-- statement:
--   Carlson's lowering relation 8.5(1), in pole-free regularized form. It is
--   valid even at `a = 1` and coincident nodes, though solving for the left-hand
--   function then requires the usual nonvanishing hypotheses.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean#L116-L142
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/IntegerParameters.lean#L116-L142

module
public import Definitions.hex_26.hex_76.Def_Carlson_R_ZeroParameter
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_2d.hex_05.Def_Dirichlet_Average_ContinuedRelations
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Definitions.hex_09.hex_25.Def_Carlson_R_IntegerParameters
set_option autoImplicit true
@[expose] public section
open Complex Polynomial ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι] [Nonempty ι]
omit [Nonempty ι]

theorem DirichletTransform.regCarlsonRContinued_lower (a : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) (i j : ι) :
    (a - 1) * (z i - z j) * regCarlsonRContinued (-a) z hz b =
      regCarlsonRContinued (1 - a) z hz (b - Pi.single i 1) -
        regCarlsonRContinued (1 - a) z hz (b - Pi.single j 1) := by sorry
