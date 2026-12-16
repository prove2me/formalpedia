-- Prove2me | Theorems.hex_fd.hex_ce.Thm_GlobalTheory_TwTopLaw_xiZ_br_inv
-- name    : GlobalTheory.TwTopLaw.xiZ_br_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:05:18.293685+00:00
-- url     : https://prove2.me/theorems/fdce28ec-c168-55c3-b266-349e896fda0c
-- title:
--   Tw Top Law: xi Z br inv
-- statement:
--   The Tw Top Law construction uses the xi Z br inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopLevelDatumTransformAtTwistPrimeUnderLevels.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopLevelDatumTransformAtTwistPrimeUnderLevels.lean#L35-L41

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_e5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopLevelDatumTransformAtTwistPrimeUnderLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwTopLaw
open Matrix
variable {k K : Type} [CommRing k] [Field K]

theorem GlobalTheory.TwTopLaw.xiZ_br_inv (ξ : kˣ →* Kˣ) {n r d : ℕ} (hn : n = r + d) (A B : Matrix (Fin n) (Fin n) k) (hA : LLz r A) (h : A * B = 1) :
    xiZ ξ (A.submatrix (brI hn) (brI hn)).det * xiZ ξ (B.submatrix (brI hn) (brI hn)).det = 1 := by sorry
