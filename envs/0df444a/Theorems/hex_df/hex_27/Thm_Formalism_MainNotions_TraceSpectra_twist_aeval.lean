-- Prove2me | Theorems.hex_df.hex_27.Thm_Formalism_MainNotions_TraceSpectra_twist_aeval
-- name    : Formalism.MainNotions.TraceSpectra.twist_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:15:26.549842+00:00
-- url     : https://prove2.me/theorems/df27fa91-6c9d-5b6b-b085-7057d4ac675b
-- title:
--   Trace Spectra: twist aeval
-- statement:
--   The Trace Spectra construction uses the twist aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/ValGen.lean#L108-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AevalValuation/ValGen.lean#L108-L144

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
import Definitions.hex_df.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TwistedMonomialFiltration_TwistSubXMemSupported
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
open Formalism.MainNotions.G Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting Formalism.MainNotions.TestSideWords.TwistedFiltration.G1
variable {Kf : Type} [Field Kf] {ι κ : Type} {n : ℕ}

theorem Formalism.MainNotions.TraceSpectra.twist_aeval (LL : Letters ι) (LL' : Letters κ) (S L : Set ι) (S' : Set κ) (f : ι → κ)
    (g : ι × Fin n → MvPolynomial (κ × Fin n) Kf) (F : MvPolynomial (ι × Fin n) Kf)
    (hF : F ∈ supported Kf {v : ι × Fin n | v.1 ∈ L})
    (h1 : ∀ v : ι × Fin n, v.1 ∈ L → v.1 ∈ S → g v = X (f v.1, v.2) ∧ f v.1 ∈ S' ∧ LL'.vec (f v.1) = LL.vec v.1)
    (h2 : ∀ v : ι × Fin n, v.1 ∈ L → v.1 ∉ S → g v ∈ supported Kf {u : κ × Fin n | u.1 ∉ S'}) (j : Fin n) :
    twistSub LL' S' j (aeval g F) = thetaG g (twistSub LL S j F) := by sorry
