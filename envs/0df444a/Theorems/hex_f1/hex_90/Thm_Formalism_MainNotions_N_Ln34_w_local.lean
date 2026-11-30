-- Prove2me | Theorems.hex_f1.hex_90.Thm_Formalism_MainNotions_N_Ln34_w_local
-- name    : Formalism.MainNotions.N.Ln34.w_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:00:57.103633+00:00
-- url     : https://prove2.me/theorems/f1906271-73ba-5470-95df-ea7bb7f42a0e
-- title:
--   Ln34: w local
-- statement:
--   The Ln34 construction uses the w local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/WLocal.lean#L176-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/WLocal.lean#L176-L282

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)

theorem Formalism.MainNotions.N.Ln34.w_local [IsDomain O] (T₁ T₂ : LocLat G Qp LL O) (F : LatHom T₁.L T₂.L) (π' f t : LetA O n)
    (c₀ d : O) (s' : ℕ) (w : (LetA O n)ˣ) (hw : π' = (w : LetA O n) * letπ ^ s') (hπA : π' ∈ W.AΔ)
    (hπΔ : ∀ δ ∈ W.DelF, W.γA δ π' = π') (hEE : IsUnit (algebraMap (LetA O n) W.EE π'))
    (hf : W.γA W.gam π' = π' * f) (ht : f - algebraMap O (LetA O n) c₀ = π' * t)
    (hγ₁ : ∀ y ∈ W.NΔ T₁, ∃ e ∈ W.N T₁, W.γD T₁ W.gam y - y = π' • e)
    (hγ₂ : ∀ y ∈ W.NΔ T₂, ∃ e ∈ W.N T₂, W.γD T₂ W.gam y - y = π' • e)
    (a : ℕ) (hW1 : ∀ c : ZMod n, ∀ y ∈ NcS W T₂ c, ∃ x ∈ NcS W T₁ c, W.map F x = π' ^ a • y)
    (hd : ∀ k ∈ Finset.range (2 * a),
      (∏ m ∈ (Finset.range (2 * a)).erase k, (c₀ ^ k - c₀ ^ m)) ∣ d) (hd0 : d ≠ 0) :
    ∀ c : ZMod n, ∀ y ∈ NcS W T₂ c, ∃ x ∈ NcS W T₁ c, W.map F x = d • y := by sorry
