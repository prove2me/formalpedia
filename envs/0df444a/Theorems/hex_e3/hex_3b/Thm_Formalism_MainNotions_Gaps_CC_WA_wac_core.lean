-- Prove2me | Theorems.hex_e3.hex_3b.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_core
-- name    : Formalism.MainNotions.Gaps.CC.WA.wac_core
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:27.941218+00:00
-- url     : https://prove2.me/theorems/e33b56b9-b1d1-527e-a78a-8944a52edd14
-- title:
--   WA: wac core
-- statement:
--   The WA construction uses the wac core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean#L711-L756
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean#L711-L756

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.CC.WA.wac_core (σ : E →ₐ[F] E) (J : Matrix n n E) (hσσ : ∀ e, σ (σ e) = e)
    (hθ : ∃ θ, σ θ ≠ θ) (hJ : IsHerm (σ : E →+* E) J) (hJd : IsUnit J.det)
    (v : HeightOneSpectrum (𝓞 F)) (g : GL n (E ⊗[F] v.adicCompletion F))
    (hg : g ∈ UPts σ J (v.adicCompletion F)) (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ γ ∈ UJ (σ : E →+* E) J, ∀ i j, ∃ s ∈ tensInt (F := F) (v.adicCompletion F) (intOE E)
        (v.adicCompletionIntegers F).toSubring,
      (g : Matrix n n (E ⊗[F] v.adicCompletion F)) i j -
          inclE (F := F) (v.adicCompletion F) ((γ : Matrix n n E) i j) =
        inclE (F := F) (v.adicCompletion F) (algebraMap F E (D : F)) * s := by sorry
