-- Prove2me | Theorems.hex_dc.hex_10.Thm_LateralTheory_E_BinPfChains_chainsCoprod
-- name    : LateralTheory.E.BinPfChains.chainsCoprod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:02:12.409137+00:00
-- url     : https://prove2.me/theorems/dc10529f-25d2-4b29-a139-f282f6a94f0e
-- title:
--   Bin Pf Chains: chains Coprod
-- statement:
--   The Bin Pf Chains construction uses the chains Coprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BinPfChains.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BinPfChains.lean#L16-L22

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_30.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_BinPfChains
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.BinPfChains
variable (R : Type) [CommRing R]

theorem LateralTheory.E.BinPfChains.chainsCoprod : LateralTheory.E.BinPf.ChainsCoprod := by sorry
