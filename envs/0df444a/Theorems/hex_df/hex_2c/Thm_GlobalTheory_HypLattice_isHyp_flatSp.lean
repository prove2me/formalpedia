-- Prove2me | Theorems.hex_df.hex_2c.Thm_GlobalTheory_HypLattice_isHyp_flatSp
-- name    : GlobalTheory.HypLattice.isHyp_flatSp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:54:53.774592+00:00
-- url     : https://prove2.me/theorems/df2cbfbb-63e0-5946-9f66-86640dc83dd9
-- title:
--   Hyp Lattice: is Hyp flat Sp
-- statement:
--   The Hyp Lattice construction uses the is Hyp flat Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L237-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualCHyperbolicExtensionLatticeConjStable.lean#L237-L264

import Mathlib
import Definitions.hex_a2.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_FlatSpaceComponents
import Definitions.hex_1d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCHyperbolicExtensionLatticeConjStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain
open scoped nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HypLattice
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents Formalism.L2.Herm
variable {D : D7}

theorem GlobalTheory.HypLattice.isHyp_flatSp {Y X : HSp D} {ι : X.V →ₗ[D.host.E] Y.V} {z : Y.V} {ρ : ℕ} {e f : Fin ρ → Y.V} {c : D.host.E}
    (hc : c ≠ 0) (H : IsDec Y X ι (fun _ : Fin 1 => z) c e f) : IsHyp Y (flatSp Y X ι z) e f := by sorry
