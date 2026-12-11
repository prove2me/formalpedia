-- Prove2me | Theorems.hex_f2.hex_7a.Thm_TaoFinitaryISP_fisp0_imp_isp2
-- name    : TaoFinitaryISP.fisp0_imp_isp2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T13:59:21.958979+00:00
-- url     : https://prove2.me/theorems/f27a4424-1ced-5282-b032-60cf69063731
-- title:
--   Tao (2010), Conjecture 7, finitary ⇒ infinitary direction — FISP0 implies ISP2
-- statement:
--   One direction of Conjecture 7 of Tao's post: FISP0 implies ISP2, with `ISP2` and `FISP0` exactly as in the bundle `Definitions.Def_TaoFinitaryISP_Defs` of the mission *Tao (2010): finitary consequences of the invariant subspace problem*.
--
--   The post proves it in the paragraph "Proof of ISP2 assuming FISP0", by a case split on whether the family of minimal tuples $(N_1,\dots,N_m)$, $m>1$, admitting no tight unit vectors $v,w$ with $|\langle T^nv,w\rangle|\le 2/m$ for $0\le n\le m$, is a barrier. Together with `TaoFinitaryISP.isp2_imp_fisp0` it gives Conjecture 7, `TaoFinitaryISP.isp2_iff_fisp0`.
-- source:
--   T. Tao, Finitary consequences of the invariant subspace problem, blog post, 29 June 2010, https://terrytao.wordpress.com/2010/06/29/finitary-consequences-of-the-invariant-subspace-problem/, Conjecture 7, the paragraph "Proof of ISP2 assuming FISP0"

import Definitions.hex_ea.hex_f7.Def_TaoFinitaryISP_Defs

namespace TaoFinitaryISP

theorem fisp0_imp_isp2 : FISP0 → ISP2 := by sorry

end TaoFinitaryISP
