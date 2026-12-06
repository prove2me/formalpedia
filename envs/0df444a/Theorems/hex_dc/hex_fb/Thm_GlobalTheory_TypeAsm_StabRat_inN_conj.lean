-- Prove2me | Theorems.hex_dc.hex_fb.Thm_GlobalTheory_TypeAsm_StabRat_inN_conj
-- name    : GlobalTheory.TypeAsm.StabRat.inN_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:47:42.34904+00:00
-- url     : https://prove2.me/theorems/dcfbb24e-5637-54b1-aeb4-4f0e4f1a2c6d
-- title:
--   Stab Rat: in N conj
-- statement:
--   The Stab Rat construction uses the in N conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagToFrameOfNonzeroLevelIsotropicEq.lean#L22-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagToFrameOfNonzeroLevelIsotropicEq.lean#L22-L52

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagToFrameOfNonzeroLevelIsotropicEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.StabRat
open Formalism.HermitianLatticeCounting.S6
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}

theorem GlobalTheory.TypeAsm.StabRat.inN_conj {F G : FlagD H r} (g : V ≃ₗ[K] V) (hg : ∀ x y, H.B (g x) (g y) = H.B x y)
    (he : ∀ a, G.e a = g (F.e a)) (n : V ≃ₗ[K] V) :
    G.InN (n : V →ₗ[K] V) ↔ F.InN ((g⁻¹ * n * g : V ≃ₗ[K] V) : V →ₗ[K] V) := by sorry
