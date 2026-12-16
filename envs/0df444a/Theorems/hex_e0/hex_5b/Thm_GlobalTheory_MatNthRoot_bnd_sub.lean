-- Prove2me | Theorems.hex_e0.hex_5b.Thm_GlobalTheory_MatNthRoot_bnd_sub
-- name    : GlobalTheory.MatNthRoot.bnd_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-11T06:44:06.895728+00:00
-- url     : https://prove2.me/theorems/e05b4e1a-0b69-5cbc-96ca-391e7dc290d3
-- title:
--   Mat Nth Root: bnd sub
-- statement:
--   The Mat Nth Root construction uses the bnd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulPow.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OneAddSmulPow.lean#L27-L28

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MatNthRoot
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {N : ℕ}
variable {r s : WithZero (Multiplicative ℤ)} {X Y : Matrix (Fin N) (Fin N) (P.adicCompletion E)}

theorem GlobalTheory.MatNthRoot.bnd_sub (hX : Bnd r X) (hY : Bnd r Y) : Bnd r (X - Y) := by sorry
