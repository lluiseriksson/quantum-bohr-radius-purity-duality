"""AST-audited zero-float pytest suite for quantum Boolean & Bohr radii."""

from __future__ import annotations

import ast
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))

import verify_zero_float as vzf  # noqa: E402


def _audit_zero_float_ast(file_path: pathlib.Path) -> None:
    """Assert zero float literals and zero '/' (ast.Div) operators in source AST."""
    tree = ast.parse(file_path.read_text(encoding="utf-8"), filename=str(file_path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(
                f"Forbidden float literal {node.value!r} at {file_path}:{node.lineno}"
            )
        if isinstance(node, ast.Div):
            raise AssertionError(
                f"Forbidden '/' (ast.Div) operator at {file_path}:{getattr(node, 'lineno', '?')}"
            )


def test_zero_float_ast_audit() -> None:
    _audit_zero_float_ast(ROOT.joinpath("scripts", "verify_zero_float.py"))
    _audit_zero_float_ast(pathlib.Path(__file__).resolve())


def test_theorem1_purity_weight_enumerator() -> None:
    res = vzf.verify_theorem1_purity_weight_enumerator()
    assert res["purity_identity_n1_to_n3"] is True
    assert res["schmidt_n2_exact"] is True
    assert res["optimal_c_equalized"] is True


def test_theorem2_exact_qbr_all() -> None:
    res = vzf.verify_theorem2_exact_qbr_all()
    assert res["pauli_n1_n2_exact_equality"] is True
    assert set(res["householder_qudit_K2_to_K4"].keys()) == {2, 3, 4}


def test_theorem3_phase_transition_and_weingarten() -> None:
    res = vzf.verify_theorem3_phase_transition_and_weingarten()
    assert res["r1_haar_beats_prod_all_K"] is True
    assert res["s4_derangements"] == {"(2,2)": 3, "(4)": 6}
    assert res["beta_exact_moments"] == {1: "1/2", 2: "3/8", 3: "35/128"}


def test_theorem4_nonhermitian_collapse_and_l2() -> None:
    res = vzf.verify_theorem4_nonhermitian_collapse_and_l2()
    assert res["nonhermitian_collapse_K2_K3_K4"] is True
    assert res["l2_bohr_n1_K2_exact_saturation"] is True


def test_theorem5_homogeneous_separation() -> None:
    res = vzf.verify_theorem5_homogeneous_separation()
    assert res["exact_log_n_cancellation"] is True
