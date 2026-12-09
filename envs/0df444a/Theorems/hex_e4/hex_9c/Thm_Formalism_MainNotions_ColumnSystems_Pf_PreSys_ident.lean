-- Prove2me | Theorems.hex_e4.hex_9c.Thm_Formalism_MainNotions_ColumnSystems_Pf_PreSys_ident
-- name    : Formalism.MainNotions.ColumnSystems.Pf.PreSys.ident
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T00:06:11.856693+00:00
-- url     : https://prove2.me/theorems/e49c47e9-85ba-5885-9341-bcd06379f5bc
-- title:
--   Pre Sys: ident
-- statement:
--   The Pre Sys construction uses the ident property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L112-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/MonomialSumEqProdTensor.lean#L112-L126

import Definitions.hex_61.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_PreSys
import Definitions.hex_54.hex_10.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_DivDerZero
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [instance] PreSys.finC PreSys.finM
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {w : O} {mu : ℝ} {β : GlobalTheory X}
  {L : LvDat C0 CE1 CE2 mu X β} {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)} {Std : MonH X}

theorem Formalism.MainNotions.ColumnSystems.Pf.PreSys.ident (P : PreSys C0 CE1 CE2 X O w mu β L G Std) (nC : ∀ j, P.ιC j → ℕ)
    (nH : ∀ j, Fin (BDk C0 CE1 CE2 mu X β j).T.t → ℕ) (nM : P.ιM → ℕ) (M : MonH X) :
    P.sgR * ((∏ j, ∏ a, P.sgC j a ^ nC j a) * ((∏ j, ∏ i, P.sgH j i ^ nH j i) *
        ∏ a, (monomial (P.aM a) (1 : KK O) : RHH O X) ^ nM a)) * monomial M 1 =
      (∏ j, L.head O j (nH j) (∏ a, P.Kc j a ^ nC j a)) *
        monomial (P.R + ((∑ j, ∑ a, nC j a • P.pl j a) + ∑ a, nM a • P.aM a) + M) 1 := by sorry
