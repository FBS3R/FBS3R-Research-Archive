#!/usr/bin/env python3
"""Make a single-column preprint version (standard `article` class) of the REVTeX source.

The REVTeX file s3_capacity_bekenstein.tex is the journal source. This script only changes
the document class, the title block and two environments, so that the text, equations,
theorems and references of the preprint PDF are identical to the journal source.
Usage: python3 make_preprint.py  ->  writes s3_capacity_bekenstein_preprint.tex
"""
import re, sys, pathlib

src = pathlib.Path(__file__).with_name("s3_capacity_bekenstein.tex").read_text()

head = r"""\documentclass[11pt,a4paper]{article}
\usepackage[margin=2.4cm]{geometry}
\usepackage{amsmath,amssymb}
\usepackage{url}
\sloppy\emergencystretch=3em
\newenvironment{ruledtabular}{}{}
\newenvironment{acknowledgments}{\section*{Acknowledgments}}{}
"""
src = re.sub(r"\\documentclass\[[^\]]*\]\{revtex4-2\}\n", lambda m: head, src, count=1)
src = src.replace("\\usepackage{xurl}\n", "")

# title block: authors, e-mails, ORCID iDs, affiliation
m = re.search(r"\\author\{Andrei Preece\}.*?\\date\{([^}]*)\}", src, re.S)
if not m:
    sys.exit("title block not found")
date = m.group(1)
authors = r"""\author{Andrei Preece\thanks{Independent Researcher, Berlin, Germany.
andre.preece@web.de, ORCID \href{https://orcid.org/0009-0004-5978-795X}{0009-0004-5978-795X}}
\and Boris Batenin\thanks{Independent Researcher, Berlin, Germany.
batenin@web.de, ORCID \href{https://orcid.org/0009-0000-7027-8583}{0009-0000-7027-8583}}}
\date{%s}""" % date
src = src[:m.start()] + authors + src[m.end():]

# PDF metadata
src = src.replace("\\begin{document}", "\\hypersetup{pdftitle={Exact distinguishability capacities of squashed three-spheres, "
                  "sharp Bekenstein-type constants on the Einstein static universe, and a universal "
                  "state-counting law, with machine-checked proofs}, pdfauthor={Andrei Preece, Boris Batenin}}\n"
                  "\\begin{document}", 1)

# abstract after \maketitle
a = re.search(r"\\begin\{abstract\}.*?\\end\{abstract\}\n", src, re.S)
abstract = a.group(0)
src = src[:a.start()] + src[a.end():]
src = src.replace("\\maketitle\n", "\\maketitle\n" + abstract, 1)

out = pathlib.Path(__file__).with_name("s3_capacity_bekenstein_preprint.tex")
out.write_text(src)
print("wrote", out.name)
