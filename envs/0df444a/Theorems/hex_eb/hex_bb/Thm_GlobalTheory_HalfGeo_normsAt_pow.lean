-- Prove2me | Theorems.hex_eb.hex_bb.Thm_GlobalTheory_HalfGeo_normsAt_pow
-- name    : GlobalTheory.HalfGeo.normsAt_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:22:54.798457+00:00
-- url     : https://prove2.me/theorems/ebbb9ef5-7e6a-5f90-a65f-5f6a0b8ab36c
-- title:
--   Half Geo: norms At pow
-- statement:
--   The Half Geo construction uses the norms At pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorBundleResult.lean#L41-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorBundleResult.lean#L41-L70

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModel
import Definitions.hex_72.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorPower
import Definitions.hex_ab.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverNormsPullbackPower
import Definitions.hex_88.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricPullback
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleResult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.HtGen GlobalTheory.TrivFlag GlobalTheory.WholeFlag
open Formalism.MainNotions.DIV.Cons (intO)
open MonObj
open scoped TensorProduct NNReal
open GlobalTheory GlobalTheory.HalfGeo
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.HalfGeo.normsAt_pow {F : Type} [Field F] [NumberField F] {Y : Var F} {V : Cover Y} {L : LB V.X} {p : ℕ}
    {W : Y.X.Opens} {f : Y.X → Y.Fn} {l : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ}
    (h : NormsAt V L p W f l) (k : ℕ) :
    NormsAt V (lbPow L k) p W (fun y => f y ^ k) fun v e y => (k : ℝ) * l v e y := by sorry
