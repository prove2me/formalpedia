-- Prove2me | Theorems.hex_f4.hex_44.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_hk_esymm_smul
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.hk_esymm_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:33:23.685139+00:00
-- url     : https://prove2.me/theorems/f4443274-8dae-4d5a-86c8-ae0e3cf83398
-- title:
--   Pf: hk esymm smul
-- statement:
--   The Pf construction uses the hk esymm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HkEsymmSmul.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/HkEsymmSmul.lean#L35-L40

import Definitions.hex_24.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CoupledSumOfEntries
import Definitions.hex_33.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkEsymmSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK

theorem Formalism.MainNotions.FormalGroupSystem.Pf.hk_esymm_smul {K σ : Type} [Field K] [Fintype σ] (c : K) (f : σ → K) (l : ℕ) :
    MvPolynomial.eval (fun x => c * f x) (MvPolynomial.esymm σ K l) =
      c ^ l * MvPolynomial.eval f (MvPolynomial.esymm σ K l) := by sorry
