-- Prove2me | Theorems.hex_f8.hex_07.Thm_Formalism_L2_psi_mem_E_iff
-- name    : Formalism.L2.psi_mem_E_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:45:19.912276+00:00
-- url     : https://prove2.me/theorems/f80730bc-728e-5ac0-a975-5038197a65fe
-- title:
--   L2: psi mem E iff
-- statement:
--   The L2 construction uses the psi mem E iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L172-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L172-L193

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.psi_mem_E_iff (T : NormalizedLocalCompatibility D M) (hact : PsiAct T) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc}
    (h : i ∈ D.nd.locs j w) (x : D.nd.X i) (y : TensorProduct (D.nd.O i) (FractionRing (D.nd.O i)) (D.nd.Mt i)) :
    y ∈ heckeEig (D.nd.T i) (D.nd.act i) x ↔
      T.Psi j w i h y ∈ NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1 := by sorry
