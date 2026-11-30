-- Prove2me | Theorems.hex_fa.hex_56.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_div_one
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_div_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:57:09.818427+00:00
-- url     : https://prove2.me/theorems/fa5606ed-fbc4-5612-8593-1ed6b2f3b42f
-- title:
--   symbol Generator Data: dv div one
-- statement:
--   The symbol Generator Data construction uses the dv div one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L130-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L130-L161

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_div_one (hE : FieldMultidegreeDivisibility) (LL : Letters ι) (S : Set ι) (A : Fin r → ι) (hinj : Function.Injective A)
    (hA : ∀ l, A l ∈ S ∧ LL.vec (A l) = true) (d : ι → ℕ) (G : MvPolynomial (ι × Fin r) R0) (hG : G ∈ Pol R0 r d)
    (n : ℕ) (hval : (((otherVectorDegree LL S A d : ℤ) + (n : ℤ) : ℤ) : WithTop ℤ) ≤ valS LL S G) :
    ∃ Qt : MvPolynomial (ι × Fin r) R0, Qt ∈ Pol R0 r (d - n • dv_eA A) ∧ G = letterDeterminant R0 A ^ n * Qt ∧
      ∀ (S' : Set ι) (t : ℤ), ((t : ℤ) : WithTop ℤ) ≤ valS LL S' G → ((t - (n : ℤ) : ℤ) : WithTop ℤ) ≤ valS LL S' Qt := by sorry
