-- Prove2me | Theorems.hex_f1.hex_77.Thm_P2M_GlobalTheory_LocBasisInt_norm_natCast_eq_one__f50d739ce0bd
-- name    : P2M_GlobalTheory_LocBasisInt_norm_natCast_eq_one__f50d739ce0bd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T13:58:22.537572+00:00
-- url     : https://prove2.me/theorems/f177dd84-385c-5af2-9490-879f7f5a3ddb
-- title:
--   P2 M Global Theory Loc Basis Int norm nat Cast eq one  f50d739ce0bd: P2 M Global Theory Loc Basis Int norm nat Cast eq one  f50d739ce0bd
-- statement:
--   The P2 M Global Theory Loc Basis Int norm nat Cast eq one  f50d739ce0bd construction uses the P2 M Global Theory Loc Basis Int norm nat Cast eq one  f50d739ce0bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalBasisIntegralRelativeAdelicPoint.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalBasisIntegralRelativeAdelicPoint.lean#L32-L35

import Mathlib
import Definitions.hex_1d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamGApply
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_63.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalBasisIntegralRelativeAdelicPoint
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpFrame GlobalTheory.ExpTie GlobalTheory.FrameOf
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.LD Formalism.GradedWeylDivisibility MvPolynomial
open GlobalTheory.FrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocBasisInt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_LocBasisInt_norm_natCast_eq_one__f50d739ce0bd {m : ℕ} (hm : ¬ l ∣ m) : ‖(m : PadicAlgCl l)‖ = 1 := by sorry

alias «GlobalTheory».«LocBasisInt».«norm_natCast_eq_one'» := P2M_GlobalTheory_LocBasisInt_norm_natCast_eq_one__f50d739ce0bd
