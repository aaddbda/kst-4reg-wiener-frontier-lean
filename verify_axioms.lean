import KSTFrontier

/-!
Axiom Audit for `KSTFrontier`: verifies every exported theorem depends strictly on a subset of
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero custom axioms).
-/

#print axioms RouteC.two_mul_wienerIndex
#print axioms RouteC.card_ball3_le
#print axioms RouteC.card_ball3_adj_deg3_le
#print axioms RouteC.card_ball3_adj_deg2_le
#print axioms RouteC.card_ball3_deg3_adj_deg3_le
#print axioms RouteC.non_4reg_chemical_wiener_lb
#print axioms RouteC.non_4reg_chemical_wiener_lb_strong
#print axioms RouteC.non_4reg_chemical_wiener_lb_neighbor
#print axioms RouteC.connected_and_dist_le_of_parent
#print axioms RouteC.kst_conjecture2_of_parent_cert
#print axioms RouteC.kst_conjecture2_of_parent_cert_strong
#print axioms RouteC.KSTCert43.kst_conjecture2_holds_n43
#print axioms RouteC.KSTCert44.kst_conjecture2_holds_n44
