require import AllCore Real List.
require import F4_Successor_Admission F4_L6_Global_Conditional_Bound.
require import F4_L5_QPT_Blackbox_Bridge.
require import F4_External_FreshQ_Criterion.

(* This theorem connects the structural successor-admission result to the
   existing quantitative L6 composition. Its adjacent-world inequalities are
   explicit premises: the native Product trace does not establish them merely
   by executing E2 and E3. In particular, ff_fresh_update_path and
   ff_committer_own_path_verified and ff_target_is_recipient are still
   source-to-model/secret-source obligations.
   The conjunctive conclusion does not itself identify P.real with the
   selected native Q3 exporter: that game correspondence is an open premise.
   The archive view vetoes a matching retained-root/future-archive route;
   proving that its fields match the Product execution, or that the route
   probability is negligible, remains a separate native-to-game obligation.
   The frozen v1.0 challenger is unchanged and still rejects all challenges
   following a successful disclosure. *)

lemma f4_c1_e2_e3_conditional_successor_secrecy
    (P <: L6ProductWorlds)
    (G <: L5Generator{-P}) (H <: L5Hmac{-P,-G})
    (E <: L5Exporter{-P,-G,-H})
    (A <: L5QPTAdversary{-P,-G,-H,-E})
    (exposure recovery honest ch : f4_fresh_event)
    (archive : f4_recovery_archive_view)
    (aux0 : l5_qaux) covered refined serviced
    eps_gen eps_hmac eps_exporter eps_ref bad_cc eps_svc eps_env &m :
  exposure.`ff_kind = f4_kind_corrupt =>
  exposure.`ff_member_active =>
  exposure.`ff_group = ch.`ff_group =>
  exposure.`ff_secret_kind = ch.`ff_secret_kind =>
  exposure.`ff_index < recovery.`ff_index =>
  recovery.`ff_index < honest.`ff_index =>
  honest.`ff_index < ch.`ff_index =>
  recovery.`ff_epoch_before = exposure.`ff_epoch_after =>
  recovery.`ff_epoch_after = recovery.`ff_epoch_before + 1 =>
  honest.`ff_epoch_before = recovery.`ff_epoch_after =>
  honest.`ff_epoch_after = honest.`ff_epoch_before + 1 =>
  ch.`ff_epoch_after = honest.`ff_epoch_after =>
  recovery.`ff_kind = f4_kind_internal_commit =>
  recovery.`ff_group = ch.`ff_group =>
  recovery.`ff_committer = exposure.`ff_member =>
  recovery.`ff_accepted => recovery.`ff_authenticated =>
  recovery.`ff_full_update_path => recovery.`ff_fresh_update_path =>
  recovery.`ff_committer_own_path_verified =>
  honest.`ff_kind = f4_kind_internal_commit =>
  honest.`ff_group = ch.`ff_group =>
  honest.`ff_committer <> exposure.`ff_member =>
  honest.`ff_accepted => honest.`ff_authenticated =>
  honest.`ff_epoch_before < honest.`ff_epoch_after =>
  honest.`ff_full_update_path => honest.`ff_fresh_update_path =>
  honest.`ff_target_is_recipient =>
  ch.`ff_kind = f4_kind_challenge =>
  !f4_recovery_archive_reaches_selected archive ch =>
  `|Pr[P.real(aux0) @ &m : res] - covered| <= bad_cc =>
  `|covered - refined| <= eps_ref =>
  serviced = Pr[L5G0(G,H,E,A).main(aux0) @ &m : res] =>
  `|refined - serviced| <= eps_svc =>
  `|Pr[L5GenReal(G,H,E,A).main(aux0) @ &m : res] -
    Pr[L5GenIdeal(G,H,E,A).main(aux0) @ &m : res]| <= eps_gen =>
  `|Pr[L5HmacReal(G,H,E,A).main(aux0) @ &m : res] -
    Pr[L5HmacIdeal(G,H,E,A).main(aux0) @ &m : res]| <= eps_hmac =>
  `|Pr[L5ExporterReal(G,H,E,A).main(aux0) @ &m : res] -
    Pr[L5ExporterIdeal(G,H,E,A).main(aux0) @ &m : res]| <= eps_exporter =>
  `|Pr[L5G3(G,H,E,A).main(aux0) @ &m : res] -
    Pr[P.ideal(aux0) @ &m : res]| <= eps_env =>
  f4_successor_freshq_with_recovery [exposure; recovery; honest] ch archive /\
  `|Pr[P.real(aux0) @ &m : res] - Pr[P.ideal(aux0) @ &m : res]| <=
    l6_global_bound
      (l5_qpt_classical_bound eps_gen eps_hmac eps_exporter)
      eps_ref bad_cc eps_svc eps_env.
proof.
  move=> hkind hactive hgroup hsecret h01 h12 h23
    hepoch01 hepoch2 hepoch23 hepoch_inc hepochq
    hrkind hrgroup hrmember hracc hrauth hrpath hrfresh hrrecipient
    hkind3 hgroup3 hother hacc3 hauth3 hepoch3 hpath3 hfresh3
    hrecipient3 hchallenge harchive hcc href hserviced hsvc hgen hhmac hexporter henv.
  split.
  + rewrite /f4_successor_freshq_with_recovery.
    split; last exact harchive.
    exact (f4_c1_e2_e3_admits_successor_challenge
      exposure recovery honest ch hkind hactive hgroup hsecret h01 h12 h23
      hepoch01 hepoch2 hepoch23 hepoch_inc hepochq
      hrkind hrgroup hrmember hracc hrauth hrpath hrfresh hrrecipient
      hkind3 hgroup3 hother hacc3 hauth3 hepoch3 hpath3 hfresh3
      hrecipient3 hchallenge).
  + exact (f4_global_conditional_qpt_bound P G H E A aux0 covered refined
      serviced eps_gen eps_hmac eps_exporter eps_ref bad_cc eps_svc eps_env
      &m hcc href hserviced hsvc hgen hhmac hexporter henv).
qed.
