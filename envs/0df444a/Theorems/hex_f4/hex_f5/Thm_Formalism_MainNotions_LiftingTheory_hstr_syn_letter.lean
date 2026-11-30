-- Prove2me | Theorems.hex_f4.hex_f5.Thm_Formalism_MainNotions_LiftingTheory_hstr_syn_letter
-- name    : Formalism.MainNotions.LiftingTheory.hstr_syn_letter
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:11.977333+00:00
-- url     : https://prove2.me/theorems/f4f5985b-bf70-5dc1-86f7-235f886c3e69
-- title:
--   Lifting Theory: hstr syn letter
-- statement:
--   The Lifting Theory construction uses the hstr syn letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3490-L3505
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/BaseChangePreservesUnitaryOf.lean#L3490-L3505

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable [NeZero n]

theorem Formalism.MainNotions.LiftingTheory.hstr_syn_letter (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (r : ZMod n → ℕ)
    (b : ∀ i, Fin (r i) → W.DD T) (hb : ∀ i j, b i j ∈ W.Nl T i)
    (c : (Σ i, Fin (r i)) → PowerSeries O) (i : ZMod n) :
    (letE i : LetA O n) • ((hstrSyn W T r b hb c : ↥(W.N T)) : W.DD T) =
      ∑ j, (Pi.single i (c ⟨i, j⟩) : LetA O n) • b i j := by sorry
