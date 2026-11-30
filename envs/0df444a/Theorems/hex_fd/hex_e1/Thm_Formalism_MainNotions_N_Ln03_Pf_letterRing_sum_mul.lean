-- Prove2me | Theorems.hex_fd.hex_e1.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_sum_mul
-- name    : Formalism.MainNotions.N.Ln03.Pf.letterRing_sum_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:52:28.628177+00:00
-- url     : https://prove2.me/theorems/fde1ecef-e361-5435-986c-0f54b83170d9
-- title:
--   Pf: letter Ring sum mul
-- statement:
--   The Pf construction uses the letter Ring sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/BasisCombinationMemInvariants.lean#L107-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/BasisCombinationMemInvariants.lean#L107-L111

import Definitions.hex_e9.hex_9c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_IdempotentMemInvariants
import Definitions.hex_4d.hex_a1.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_ExistsBasisOfSurjective
import Definitions.hex_ec.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_BasisCombinationMemInvariants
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    [Fintype (K →ₐ[Qp] LL)]
variable {T : LocLat G Qp LL O} {r : ℕ}
variable (B : Module.Basis (Fin r) W.EE (W.DD T)) (hB : ∀ j, ∀ δ ∈ W.DelF, W.γD T δ (B j) = B j)

theorem Formalism.MainNotions.N.Ln03.Pf.letterRing_sum_mul {i : ZMod n} {ι : Type} [Fintype ι] (a : ι → k17R W i)
    (C : ι → Fin r → k17R W i) (l : Fin r) :
    ∑ t, letterRingVal W i (a t) * letterRingVal W i (C t l) = letterRingVal W i ((∑ t, a t • C t) l) := by sorry
