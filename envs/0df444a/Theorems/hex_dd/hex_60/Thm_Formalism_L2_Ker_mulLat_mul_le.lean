-- Prove2me | Theorems.hex_dd.hex_60.Thm_Formalism_L2_Ker_mulLat_mul_le
-- name    : Formalism.L2.Ker.mulLat_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:49:25.241515+00:00
-- url     : https://prove2.me/theorems/dd60e230-da6b-51fc-a04a-77dcc938c90a
-- title:
--   Ker: mul Lat mul le
-- statement:
--   The Ker construction uses the mul Lat mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/EntryG.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/EntryG.lean#L103-L107

import Definitions.hex_9b.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_EntryG
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_69.hex_49.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_EntryG
import Theorems.hex_f8.hex_0f.Thm_Formalism_L2_AtG_EntryG_isEntryG_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField IsDedekindDomain MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
open Formalism.L2.AlgTh (KerStd SplitS)
open Formalism.L2.AtG.EntryG (IsEntryG Term isEntryG_zero)
open Formalism.DivisionValues (vw)
variable {E : Type} [Field E] [NumberField E] {H M : Type} [AddCommGroup H] [Module (𝓞 E) H] [AddCommMonoid M]

theorem Formalism.L2.Ker.mulLat_mul_le (c k : ℕ) (M : Submodule (𝓞 E) H) : mulLat (c * k) M ≤ mulLat c M := by sorry
