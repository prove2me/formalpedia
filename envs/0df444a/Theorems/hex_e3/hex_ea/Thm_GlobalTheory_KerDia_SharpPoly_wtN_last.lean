-- Prove2me | Theorems.hex_e3.hex_ea.Thm_GlobalTheory_KerDia_SharpPoly_wtN_last
-- name    : GlobalTheory.KerDia.SharpPoly.wtN_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:59:09.457529+00:00
-- url     : https://prove2.me/theorems/e3ea40fd-9c48-5a56-9430-046be77f6e65
-- title:
--   Sharp Poly: wt N last
-- statement:
--   The Sharp Poly construction uses the wt N last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SharpMemRange.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SharpMemRange.lean#L18-L28

import Definitions.hex_99.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KmapEq
import Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SharpMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.KerDia
attribute [local instance] GlobalTheory.Mem.Col2.starE
noncomputable section
open GlobalTheory GlobalTheory.KerDia GlobalTheory.KerDia.SharpPoly

theorem GlobalTheory.KerDia.SharpPoly.wtN_last {R : Ranks} (P : HCParam R) (i : ℕ) (hi : i < R.m) :
    Examples₂.wtN P (R.N (i + 1) - 1) = -wG R (P.e ⟨i, hi⟩) (i + 1) := by sorry
