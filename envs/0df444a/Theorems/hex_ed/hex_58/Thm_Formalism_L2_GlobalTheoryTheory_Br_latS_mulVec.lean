-- Prove2me | Theorems.hex_ed.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_Br_latS_mulVec
-- name    : Formalism.L2.GlobalTheoryTheory.Br.latS_mulVec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:28:00.096727+00:00
-- url     : https://prove2.me/theorems/ed58035f-6a6c-5330-a6c8-4d6bdf7b90ac
-- title:
--   Br: lat S mul Vec
-- statement:
--   The Br construction uses the lat S mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/CTExtUnitary.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/CTExtUnitary.lean#L47-L64

import Definitions.hex_09.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_TilEqLevel
import Definitions.hex_7f.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DefNOfFact
import Definitions.hex_69.hex_52.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ExistsOnOfPosDef
import Definitions.hex_08.hex_ef.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_RationalPointsLeHolds
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d1.hex_69.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_CTExtUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.GlobalTheoryTheory.Br.latS_mulVec (R : Type) [CommRing R] [Algebra F R] (S : Subring (E ⊗[F] R)) {n N : ℕ}
    (M : Matrix (Fin N) (Fin n) E) (Λ' : Submodule (𝓞 E) (Fin n → E)) (Λ : Submodule (𝓞 E) (Fin N → E))
    (hM : ∀ x ∈ Λ', M *ᵥ x ∈ Λ) :
    ∀ x ∈ latS (F := F) R S Λ', (M.map (inclE (F := F) R)) *ᵥ x ∈ latS (F := F) R S Λ := by sorry
