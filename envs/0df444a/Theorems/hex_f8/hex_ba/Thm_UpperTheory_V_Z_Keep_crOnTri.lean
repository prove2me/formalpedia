-- Prove2me | Theorems.hex_f8.hex_ba.Thm_UpperTheory_V_Z_Keep_crOnTri
-- name    : UpperTheory.V.Z.Keep.crOnTri
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:13:16.63834+00:00
-- url     : https://prove2.me/theorems/f8ba0412-5ad9-589d-ad2b-abcdbf676ab4
-- title:
--   Keep: cr On Tri
-- statement:
--   The Keep construction uses the cr On Tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/UpperTriangularPlaces/CrOnTri.lean#L269-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/UpperTriangularPlaces/CrOnTri.lean#L269-L277

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_00.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PrF
import Definitions.hex_5f.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_MatrixExtendByZeroApply
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_e3.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmBilin
import Definitions.hex_7e.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmRes
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_fc.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactGroupRepDefinedOverFiniteExtension
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHost
import Definitions.hex_c8.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_UpperTriangularPlaces_CrOnTri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
open UpperTheory.V.Z.Keep.PotentialOfUnlocked

theorem UpperTheory.V.Z.Keep.crOnTri (hP : LocalPublishedTheorems) {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] (φ : Γ →* GQ l) (hφ : IsOpenEmbedding φ) {E : Type} [Field E] [Algebra ℚ_[l] E]
    [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] [TopologicalSpace E]
    [IsModuleTopology ℚ_[l] E] [IsTopologicalRing E] (H : Subgroup Γ) [H.Normal] (hH : IsOpen (H : Set Γ)) {n : ℕ}
    (t : Γ →* GL (Fin n) E) (ht : ∀ i j, Continuous fun g => (t g : Matrix (Fin n) (Fin n) E) i j)
    (κ : Fin n → Γ →* Eˣ) (w : Fin n → ℤ) (htri : UpperTri t κ) (hw : StrictAnti w)
    (hI : ∀ i, ∀ g ∈ H, φ g ∈ Iq l → κ i g = cycA l l E (φ g) ^ w i)
    (hne : ∀ i j, i < j → ∃ g, (κ i g : E) ≠ (κ j g : E) * (cycA l l E (φ g) : E)) : CrOn φ (colRep t) H := by sorry
