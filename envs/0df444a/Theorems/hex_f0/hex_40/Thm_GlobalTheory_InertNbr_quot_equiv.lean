-- Prove2me | Theorems.hex_f0.hex_40.Thm_GlobalTheory_InertNbr_quot_equiv
-- name    : GlobalTheory.InertNbr.quot_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:25:17.106585+00:00
-- url     : https://prove2.me/theorems/f040faff-837a-51a0-bfdc-046afe1690bf
-- title:
--   Inert Nbr: quot equiv
-- statement:
--   The Inert Nbr construction uses the quot equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L198-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemIdSZpowIff.lean#L198-L224

import Mathlib
import Definitions.hex_43.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneSubMemIdS
import Definitions.hex_8d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InTypeIsoSortedPos
import Definitions.hex_b9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemIdSZpowIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.L2.Col GlobalTheory.InertNbr
open Formalism.L2.DIV (Pl kP St resS oToS idS cmpS)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.InertNbr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
variable {Q : Pl E} {ε : E ⊗[F] Formalism.L2.Herm.Af F}

theorem GlobalTheory.InertNbr.quot_equiv (h : IdemOf F Q ε) {ϖ : 𝓞 E} (h1 : ϖ ∈ Q.asIdeal) (h2 : ϖ ∉ Q.asIdeal ^ 2) (d : Fin n → ℤ)
    (y b : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (hb : ε • (b.1 - 1) = b.1 - 1)
    (hD : GlobalTheory.DivDual.Dv (fun z => ∀ i, z i ∈ Formalism.L2.Herm.intAf F E) (· ∈ Formalism.L2.Herm.intAf F E) ε
      (fun i => iA F E ((ϖ : E) ^ d i)) b.1) :
    Nonempty ((Formalism.UG.CS.globLat y (stdLat E n) ⧸ (Formalism.UG.CS.globLat (y * b) (stdLat E n) ⊓
      Formalism.UG.CS.globLat y (stdLat E n)).comap (Formalism.UG.CS.globLat y (stdLat E n)).subtype) ≃ₗ[𝓞 E]
        ∀ i, 𝓞 E ⧸ Q.asIdeal ^ (d i).toNat) := by sorry
