-- Prove2me | Theorems.hex_e3.hex_32.Thm_PI_UnitaryGroupMassFormula_IAT_coord_mem
-- name    : PI.UnitaryGroupMassFormula.IAT.coord_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:31:46.334264+00:00
-- url     : https://prove2.me/theorems/e332fbea-5c1b-5254-aa11-9513f10d1118
-- title:
--   IAT: coord mem
-- statement:
--   The IAT construction uses the coord mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/NatNotMemPv.lean#L22-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IntegralityAtPrimeLattices/NatNotMemPv.lean#L22-L40

import Definitions.hex_44.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_SeenZero
import Definitions.hex_e8.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_NatNotMemPv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Host Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word}

theorem PI.UnitaryGroupMassFormula.IAT.coord_mem (A : AtTTied u) (w : D.what₂.places.Pl) (hw : Formalism.MainNotions.product_first_zeroth_parts.OverT D u w) (hseen : (D.fm u).seenP w = true)
    (v : (D.mem u).A.vT) {n : ℕ} {L : Set (Fin n → D.host.E)} {B : GL (Fin n) D.host.E}
    (hB : IsLocBasis (D.mem u).A.T L B) (x : Fin n → D.host.E) (s : 𝓞 D.host.E) (hs : s ∉ A.Pv v)
    (hx : (s : D.host.E) • x ∈ L) (a : Fin n) :
    embT D ((D.fm u).tauOf w v) ((((B⁻¹ : GL (Fin n) D.host.E) : Matrix (Fin n) (Fin n) D.host.E) *ᵥ x) a) ∈ bwA_Ow D w := by sorry
