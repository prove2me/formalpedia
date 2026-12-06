-- Prove2me | Theorems.hex_fd.hex_b7.Thm_GlobalTheory_AdIsom_BaseVec_exists_isGlueVec
-- name    : GlobalTheory.AdIsom.BaseVec.exists_isGlueVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:25.287965+00:00
-- url     : https://prove2.me/theorems/fdb7e5cd-c6ed-5e11-a5b9-9b5f32a5942e
-- title:
--   Base Vec: exists is Glue Vec
-- statement:
--   The Base Vec construction uses the exists is Glue Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L126-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L126-L270

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_19.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.BaseVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000

theorem GlobalTheory.AdIsom.BaseVec.exists_isGlueVec (D : D7) (u : D.what₂.Word) (π : 𝓞 D.host.E) (hπ : IsPi u π) (X : HSp D) (L₀ : Lat X)
    (f₀ : Pl D.host.E → Fin X.rank → EAf D) (H : IsBasePair X u π L₀ f₀) :
    ∃ f, IsGlueVec X u L₀ f ∧ ∀ w : Pl D.host.E, π ∈ w.asIdeal → idem w • f = f₀ w := by sorry
