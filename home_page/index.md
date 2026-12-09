---
# Feel free to add content and custom Front Matter to this file.
# To modify the layout, see https://jekyllrb.com/docs/themes/#overriding-theme-defaults

# layout: home
usemathjax: true
---

This project formalizes in Lean 4 and Mathlib:

* Proposition 3.8 of A. Fornasiero, P. Hieronymi and E. Walsberg,
  *How to avoid a compact set* (Adv. Math. 317, 2017): if an expansion of
  $(\mathbb R,<)$ defines a dense ω-order $D$ in an open interval $U$ and a
  suitable decoding function, then it defines every subset of $D^n$ and every
  open subset of $U^n$ (the ω-order version of Theorem A of Hieronymi and
  Tychonievich);
* consequences for expansions of the real field: defining a dense
  ω-orderable set, or a discrete set with a function of somewhere dense
  image, already defines $\mathbb Z$ and every open subset of every
  $\mathbb R^n$.
* in progress: the Strong Baire Category Theorem (Theorem 4.1 of the same
  paper), with Lemmas 3.1–3.4 of Hieronymi and Walsberg on monotone families
  of nowhere dense sets, and the resulting dichotomy for expansions of the
  real field: either $\mathbb Z$ is definable, or every $D_\Sigma$ set has
  interior or is nowhere dense.

The project is split into small modules, one per blueprint chapter, so that
later work can import only the parts it needs.

Useful links:

* [Blueprint]({{ site.url }}/blueprint/)
* [Blueprint as pdf]({{ site.url }}/blueprint.pdf)
* [Dependency graph]({{ site.url }}/blueprint/dep_graph_document.html)
* [Doc pages for this repository]({{ site.url }}/docs/)
* [Source code](https://github.com/phierony/omega-orders)
* [Zulip chat for Lean](https://leanprover.zulipchat.com/)
