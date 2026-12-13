import os
import re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def read_text(path):
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def test_no_dashes_in_tex():
    txt = read_text(os.path.join(ROOT, "paper", "main.tex"))
    assert "—" not in txt and "–" not in txt
    assert "--" not in txt


def test_no_unfinished_markers():
    txt = read_text(os.path.join(ROOT, "paper", "main.tex"))
    assert not re.search(r"\bTODO\b|\bFIXME\b|\?\?", txt)
