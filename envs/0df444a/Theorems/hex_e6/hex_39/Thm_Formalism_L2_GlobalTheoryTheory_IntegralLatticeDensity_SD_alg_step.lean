-- Prove2me | Theorems.hex_e6.hex_39.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_alg_step
-- name    : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.alg_step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:38:42.212875+00:00
-- url     : https://prove2.me/theorems/e639a6b9-281c-5cd0-8660-a3c9683dc06d
-- title:
--   SD: alg step
-- statement:
--   The SD construction uses the alg step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L117-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL3/PSelfDual.lean#L117-L180

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
variable (D : D7)
variable {D}

theorem Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.SD.alg_step (cc : Ideal (𝓞 D.host.K)) (hcc : cc ≠ ⊥) {N N' : ℕ}
    (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E))
    (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)) (hA : admitted D N N' L L')
    (X : Matrix (Fin N') (Fin N) D.host.E)
    (hX : ∀ Y ∈ YYl D L L', ∃ c ∈ cc, hYY D X Y = ((c : 𝓞 D.host.K) : D.host.K)) :
    X ∈ AddSubgroup.closure {B | ∃ c ∈ cc, ∃ Z ∈ YYl D L L',
      B = (((c : 𝓞 D.host.K) : D.host.K) : D.host.E) • Z} := by sorry
