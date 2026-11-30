-- Prove2me | Theorems.hex_f3.hex_b4.Thm_UpperTheory_V_UnitaryThreeInertia_eq_rz_of_vanE
-- name    : UpperTheory.V.UnitaryThreeInertia.eq_rz_of_vanE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:12:30.845778+00:00
-- url     : https://prove2.me/theorems/f3b42569-63ec-5092-8cd5-14798dadd932
-- title:
--   Unitary Three Inertia: eq rz of van E
-- statement:
--   The Unitary Three Inertia construction uses the eq rz of van E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ConjugatePreservesWeightFiltration.lean#L231-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/ConjugatePreservesWeightFiltration.lean#L231-L336

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_80.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_AdRepBaseLiftApply
import Definitions.hex_11.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_DefCoc
import Definitions.hex_88.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_NormCob
import Definitions.hex_6e.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_ZetaReducibleRepEqSubInvAndIsUnit
import Definitions.hex_61.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ConjugatePreservesWeightFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia

theorem UpperTheory.V.UnitaryThreeInertia.eq_rz_of_vanE :
    ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
      {G Γ ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] [Finite ι] (F : Frame O G Γ ι), F.Ok →
    F.VanE → ∀ g₁, F.Marked g₁ → ∀ [IsLocalRing (DualNumber O)] (j : ℤ), j ≤ 0 → ∀ (r : Γ →* GG 3 (DualNumber O)), F.IsPt g₁ r →
      (∀ g a b, ((r g).mat a b).fst = (r0 F.η F.Ψ g).mat a b) → (∀ g a b, F.η g = 1 → wt a b ≠ j → ((r g).mat a b).snd = 0) → r = F.rz (DualNumber O) := by sorry
