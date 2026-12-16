-- Prove2me | Theorems.hex_f8.hex_2c.Thm_GlobalTheory_TorRef_asm_hasCones_fine
-- name    : GlobalTheory.TorRef.asm_hasCones_fine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:37:54.181496+00:00
-- url     : https://prove2.me/theorems/f82cb5fa-e2f7-5f12-b33b-298fa48efc9b
-- title:
--   Tor Ref: asm has Cones fine
-- statement:
--   The Tor Ref construction uses the asm has Cones fine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationExistsOfComponents.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarizationExistsOfComponents.lean#L48-L55

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FormallyUnramifiedEtaleCompletionStatement
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationExistsOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.TorRef
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.TorRef.asm_hasCones_fine {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l}
    {Z : GMod Xo c} {φs : InvFun ℤ} {𝒩 : Finset ℕ} {φ : InvFun (𝓞 E)} (hφ : Refines H (min D.p D.q) φs 𝒩 φ)
    (hZ : HasCones (ConeO H φ) Z) : HasCones (fun _ _ _ _ _ γ => ∀ N ∈ 𝒩, IsFine N γ) Z := by sorry
