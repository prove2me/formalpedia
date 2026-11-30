-- Prove2me | Theorems.hex_fc.hex_f0.Thm_Formalism_MainNotions_N_Ln03_Pf_lambda_mem_dcris_letter
-- name    : Formalism.MainNotions.N.Ln03.Pf.lambda_mem_dcris_letter
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:29:00.835206+00:00
-- url     : https://prove2.me/theorems/fcf041b5-f792-544a-a338-14ad58b9184f
-- title:
--   Pf: lambda mem dcris letter
-- statement:
--   The Pf construction uses the lambda mem dcris letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/GaloisActionFrobeniusComm.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/GaloisActionFrobeniusComm.lean#L65-L74

import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
import Definitions.hex_f1.hex_45.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GaloisActionFrobeniusComm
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {hR : Ring9 W}
variable {T : LocLat G Qp LL O}

theorem Formalism.MainNotions.N.Ln03.Pf.lambda_mem_dcris_letter (C : Coord W (baseIdOf hR) T) (c : ZMod n) (ell : ℕ) (x : C.V)
    (hx : C.t (c - (ell : ZMod n)) x ∈ W.N T) :
    ((φVB PD (LL := LL) (V := T.V) : Module.End LL (T.V ⊗[Qp] B)) ^ ell) (W.cmp T ⟨_, hx⟩) ∈
      DcrisL PD T.ρ (W.emb c) := by sorry
