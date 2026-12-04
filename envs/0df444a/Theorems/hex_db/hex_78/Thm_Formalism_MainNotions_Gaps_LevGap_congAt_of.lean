-- Prove2me | Theorems.hex_db.hex_78.Thm_Formalism_MainNotions_Gaps_LevGap_congAt_of
-- name    : Formalism.MainNotions.Gaps.LevGap.congAt_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:01:40.370267+00:00
-- url     : https://prove2.me/theorems/db785f91-2e4d-5146-928c-ebefdb63d0cc
-- title:
--   Lev Gap: cong At of
-- statement:
--   The Lev Gap construction uses the cong At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L438-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGapTop.lean#L438-L455

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_ed.hex_8e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabfin
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] Formalism.MainNotions.Gaps.LevGap.topT'

theorem Formalism.MainNotions.Gaps.LevGap.congAt_of {ι : Type} [Fintype ι] (e : ι → 𝓞 E) (c : ℕ) (hc : c ≠ 0) (g : GL n (E ⊗[F] 𝔸))
    (hg : ∀ i j, algebraMap F (E ⊗[F] 𝔸) (c : F)⁻¹ * ((g : Matrix n n (E ⊗[F] 𝔸)) i j -
      (1 : Matrix n n (E ⊗[F] 𝔸)) i j) ∈
        comb 𝔸 (fun l => algebraMap (𝓞 E) E (e l)) '' (Set.pi Set.univ fun _ => (intAd F : Set 𝔸)))
    (v : HeightOneSpectrum (𝓞 F)) : CongAt v c (bc (prV (E := E) v) g) := by sorry
