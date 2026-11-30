-- Prove2me | Theorems.hex_fd.hex_c8.Thm_Formalism_L2_SG_Pf_isAutLam_inv
-- name    : Formalism.L2.SG.Pf.isAutLam_inv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:16:10.750919+00:00
-- url     : https://prove2.me/theorems/fdc8bdff-5a6e-5390-a424-65e997dccce7
-- title:
--   Pf: is Aut Lam inv
-- statement:
--   The Pf construction uses the is Aut Lam inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/TermDefPf.lean#L57-L64

import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_48.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TermDefPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem Formalism.L2.SG.Pf.isAutLam_inv {Λ : Submodule (𝓞 E) S.V} {g : S.V ≃ₗ[E] S.V} (hg : IsAutLam S Λ g) :
    IsAutLam S Λ g⁻¹ := by sorry
