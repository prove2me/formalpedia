-- Prove2me | Theorems.hex_fd.hex_02.Thm_Formalism_MainNotions_N_Ln03_Pf_mapLocL_cmp_map
-- name    : Formalism.MainNotions.N.Ln03.Pf.mapLocL_cmp_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:40:00.520286+00:00
-- url     : https://prove2.me/theorems/fd0259f2-a76e-5bc5-b8cc-a48618cffdd4
-- title:
--   Pf: map Loc L cmp map
-- statement:
--   The Pf construction uses the map Loc L cmp map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLocL.lean#L114-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapLocL.lean#L114-L133

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Definitions.hex_ba.hex_44.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapLocL
import Theorems.hex_a8.hex_a4.Thm_Formalism_ExponentWindows_E_Prim_QQ_map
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}

theorem Formalism.MainNotions.N.Ln03.Pf.mapLocL_cmp_map {T₁ T₂ : LocLat G Qp LL O} {C₁ : Coord W (baseIdOf hR) T₁}
    {C₂ : Coord W (baseIdOf hR) T₂} {F : LatHom T₁.L T₂.L} (hC : CoordHom C₁ C₂ F) (i : ZMod n)
    {r : ℕ} (x : C₁.V) (hx : C₁.t i x ∈ W.N T₁) (e₂ : Fin r → C₂.V) (he₂ : ∀ l, C₂.t i (e₂ l) ∈ W.N T₂)
    (a : Fin r → PowerSeries O) (ha : hC.f x = ∑ l, a l • e₂ l) :
    AlgebraTensorModule.map F.f (LinearMap.id : B →ₗ[Qp] B) (W.cmp T₁ ⟨C₁.t i x, hx⟩) =
      ∑ l, algebraMap O LL (PowerSeries.constantCoeff (a l)) • W.cmp T₂ ⟨C₂.t i (e₂ l), he₂ l⟩ := by sorry
