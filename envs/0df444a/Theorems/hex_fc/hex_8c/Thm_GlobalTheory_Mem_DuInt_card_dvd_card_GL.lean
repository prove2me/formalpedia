-- Prove2me | Theorems.hex_fc.hex_8c.Thm_GlobalTheory_Mem_DuInt_card_dvd_card_GL
-- name    : GlobalTheory.Mem.DuInt.card_dvd_card_GL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:08:53.105573+00:00
-- url     : https://prove2.me/theorems/fc8c1690-0cf9-5efa-9682-0c811b233cb9
-- title:
--   Du Int: card dvd card GL
-- statement:
--   The Du Int construction uses the card dvd card GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardDvdCardGL.lean#L122-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CardDvdCardGL.lean#L122-L154

import Mathlib
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitsCOfModEqOne
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_10.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CardDvdCardGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
open Formalism.MainNotions Formalism.L2.Col
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DuInt
variable {E V : Type} [Field E] [NumberField E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]

theorem GlobalTheory.Mem.DuInt.card_dvd_card_GL (N : Submodule (𝓞 E) V) (hN : Submodule.IsLattice E N) (w : Ideal (𝓞 E)) [hw : w.IsMaximal]
    {g : ℕ} (hg : g.Prime) (hgw : (g : 𝓞 E) ∈ w) (hn : Ideal.absNorm w = g)
    (hbig : Module.finrank ℚ E * Module.finrank E V + 1 < g) (Γ : Subgroup (V ≃ₗ[E] V)) [Finite Γ] (hΓ : Γ ≤ autLat N) :
    Nat.card Γ ∣ Nat.card (GL (Fin (Module.finrank E V)) (ZMod g)) := by sorry
