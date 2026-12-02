-- Prove2me | Theorems.hex_dd.hex_c1.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_isForm_res
-- name    : CrystallineSemistableComparison.Onto.OmegaRestriction.isForm_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T11:05:19.536088+00:00
-- url     : https://prove2.me/theorems/ddc1a232-bc7e-5aaa-99a9-6a529e2169ba
-- title:
--   Omega Restriction: is Form res
-- statement:
--   The Omega Restriction construction uses the is Form res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean#L85-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean#L85-L92

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.OmegaRestriction
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.Onto.OmegaRestriction.isForm_res {V V' : Z.Opens} (h : V' ≤ V) (k : inU q V' ≤ inU q V) {a : ℕ} (g₀ : Sec q V)
    (g : Fin a → Sec q V) (c : HV q V a a) (hc : IsForm q V g₀ g c) :
    IsForm q V' (phi q h g₀) (fun j => phi q h (g j)) ((resU (G q a) k).pull a c) := by sorry
