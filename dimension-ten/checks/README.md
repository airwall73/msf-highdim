# Dimension-ten finite inequalities

Install the packages in `requirements.txt` and run `python verify_five_bins.py`. Python assertions must be enabled. The script checks the initial Fourier bound and all five prescribed parameter intervals. It gives the exact endpoints as rational numbers. The certified numerical output is in `five_bins_verified.log`. A typeset table is in `five_bins_table.tex`.

The calculation uses the three Fitzner–van der Hofstad supplementary notebooks with the diagrammatic modifications in the accompanying mathematical note. The included `notebook_equations.json.gz` contains their parsed expressions. For optional regeneration, first obtain General.nb, Percolation.nb and SRW.nb from the original authors at https://www.fitzner.nl/noble/ and place them here. Their reference hashes appear in UPSTREAM_SHA256. Install Mathics3, then run `python extract_equations.py` and `python parse_equations.py`. The modifications appear in the Python verifier.

To regenerate the rigorous random-walk Green integral enclosure table, run `python srw_arb_cert.py`. For the short walk counts, run `c++ -O3 -std=c++17 verify_walk_counts.cc -o verify_walk_counts`, then `./verify_walk_counts > verified_walk_counts.txt`. The exposition in `arithmetic_section.tex` gives the analytic error bounds and counting multiplicities.

The main verifier assumes the separately proven initial spatial envelope, near-critical susceptibility differential bound, weighted derivative inequalities, and diagram comparisons in the accompanying note. It directly certifies the numerical inequalities conditional on those inputs.

The direct primitive estimates used for Tables 8–12, equations (B.1)–(B.5), and the enlarged bounds in equations (C.62)–(C.65) are explained in `matrix_changes.tex`. Replacements are applied before the coefficient matrices are assembled. All higher-order estimates use the positive matrix series, starting at order two. Integer case tests and the signs of every evaluated noninteger branch condition are checked.


## Remaining checks in the proof

Run these commands from this directory, using ordinary Python 3 with assertions enabled.

    python verify_initial_weights.py
    python verify_msf_subcritical.py
    python -X utf8 deleted_time_cert.py
    python critical_triangle_10.py

The first checks all lattice-site classes in the six starting diagrams. The second proves the susceptibility lower bound used at the starting point. The third uses rational arithmetic for the punctured-edge estimate and the maximum width of the continuation. The fourth checks the two smallness inequalities for the separate pointwise argument. The tables in srw10_cert.json can be regenerated with cert_srw_bessel.py. The direct forest argument in the paper uses the supplied msf_one_sided_decay.tex. Its simpler summability criterion is independent of the additional rectangular-box estimates in that earlier note.

The output of the main continuation verifier is recorded in five_bins_verified.log. To check the bundle, run sha256sum -c SHA256SUMS.
