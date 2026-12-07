-- Prove2me | Theorems.hex_e0.hex_ee.Thm_GlobalTheory_ThKCtFin_leviElt_mul
-- name    : GlobalTheory.ThKCtFin.leviElt_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:12:21.088594+00:00
-- url     : https://prove2.me/theorems/e0ee300f-dd03-56fa-87dd-f1cb69addba3
-- title:
--   Th KCt Fin: levi Elt mul
-- statement:
--   The Th KCt Fin construction uses the levi Elt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneTwistConstantTerm.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneTwistConstantTerm.lean#L23-L35

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLeviLeviElt
import Definitions.hex_fb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviElementAdaptedStatement
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviElementUniqueStatement
import Definitions.hex_7a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneAutomorphicFunctionTwistStatement
import Definitions.hex_e5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesInf
import Definitions.hex_df.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTranslatesDecompositionStatement
import Definitions.hex_71.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionMaximalCompactTwistStatement
import Definitions.hex_6f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleFiniteDecompositionStatement
import Definitions.hex_e6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFunctionTwistBoundedStatement
import Definitions.hex_aa.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneTwistConstantTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThKCtFin
noncomputable section
open GlobalTheory GlobalTheory.ThKCtFin

theorem GlobalTheory.ThKCtFin.leviElt_mul {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
    (hT : IsTriple B G X om om') {d₁ : ℕ} {W₁ : Spc F E d₁} {H' : Plane E (a + a') d₁} {i₀ i₁ : ℕ}
    (hA : H'.IsAdapted σ B G.W W₁ i₀ i₁) (t s : (AE F E)ˣ) :
    leviElt σ G.W W₁ H' (t * s) = leviElt σ G.W W₁ H' t * leviElt σ G.W W₁ H' s := by sorry
