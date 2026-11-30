-- Prove2me | Theorems.hex_fe.hex_ef.Thm_GlobalTheory_supLattice_localisation_of_unitBall
-- name    : GlobalTheory.supLattice_localisation_of_unitBall
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:45:43.739326+00:00
-- url     : https://prove2.me/theorems/feef80fa-7ad6-4a3e-a455-81b34aaf2d88
-- title:
--   Global Theory: sup Lattice localisation of unit Ball
-- statement:
--   The Global Theory construction uses the sup Lattice localisation of unit Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SupLatticeLocalisationOfUnitBall.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SupLatticeLocalisationOfUnitBall.lean#L9-L22

import Mathlib
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmulMemSupLattice
import Definitions.hex_76.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupLatticeLocalisationOfUnitBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.IndefR.Arith
open GlobalTheory

theorem GlobalTheory.supLattice_localisation_of_unitBall (LL Ks WL G : Type) [Field LL] [NumberField LL] [Field Ks]
    [NumberField Ks] [Algebra Ks LL] [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
    [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL] (W : (LL →+* ℂ) → Type) [∀ σ, NormedAddCommGroup (W σ)]
    [∀ σ, InnerProductSpace ℂ (W σ)] [Group G] (Φ : FormsL LL Ks WL W G)
    (hspan : Submodule.span Ks (Φ.MK : Set WL) = Φ.WK) (la : HeightOneSpectrum (𝓞 Ks)) (f : Φ.WK)
    (hf : ∀ y : Φ.Pt la, Φ.nrm la y f ≤ 1) :
    ∃ s : 𝓞 Ks, s ∉ la.asIdeal ∧ s • (f : WL) ∈ Φ.MK := by sorry
